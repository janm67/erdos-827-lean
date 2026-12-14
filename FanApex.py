"""Refine FanStructure with collisions forced by shared partners."""
import csv
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations as C, permutations, product
import numpy as np
from multiprocessing import Pool
from pathlib import Path
from FanStructure import DESIGNS, MIXED, unpaid, targets, formula, Solver, CardEnc, EncType

if not __debug__:
    raise RuntimeError("Enable assertions")
ROOT = Path(__file__).parent


def forced(s):
    tests = defaultdict(list)
    for i in range(8):
        line = s[4*i:4*i+4] if i < 4 else s[i-4::4]
        offset = 4 if i < 4 else 0
        for j, k in C(range(4), 2):
            if line[j] == line[k]:
                tests[j+offset, k+offset].append(i)
    return [(a, b, j, k) for (j, k), lines in tests.items() for a, b in C(lines, 2)]


def minimum(tt, start):
    if not tt:
        return 0
    keys, cl = formula(tt)
    sets = [{j for j, c in enumerate(cl) if i+1 in c} for i in range(len(keys))]
    keep = [i+1 for i, a in enumerate(sets)
            if not any(a < b or a == b and i > j for j, b in enumerate(sets))]
    cnf = [[x for x in c if x in keep] for c in cl]
    for k in range(max(start, 0), len(keep)+1):
        with Solver(name='cadical195', bootstrap_with=cnf) as solver:
            solver.append_formula(CardEnc.atmost(keep, k, top_id=len(keys),
                                                 encoding=EncType.totalizer))
            if solver.solve():
                return k
    raise AssertionError


def conditional(debt, designs):
    if not designs:
        return ''
    masks = defaultdict(int)
    for i, t in enumerate(debt):
        for u in C(t, 3):
            masks[u] |= 1 << i

    @lru_cache(None)
    def solve(mask):
        if not mask:
            return 0
        return 1 + min(solve(mask & ~v) for v in masks.values() if v & (mask & -mask))

    return 12 + min(solve(sum(1 << i for i, t in enumerate(debt) if t not in d))
                    for d in designs)


def side_count(code, design):
    # For partners j,k, link with i holds iff link with h holds
    # when the designated side is ih. A double hit forces this side.
    def color(i, j):
        return code[4*min(i,j)+max(i,j)-4]

    total = 1
    for a, b, j, k in design:
        rows = sum(color(i, j) == color(i, k) for i in (a, b))
        cols = sum(color(a, i) == color(b, i) for i in (j, k))
        if rows == cols == 2:
            return 0
        if max(rows, cols) < 2:
            total *= 6 - (rows == 1) - (cols == 1)
    return total


def analyze(arg):
    s, old = arg
    f = forced(s)
    supports = {tuple(sorted(t)) for t in f}
    ds = [d for d in DESIGNS if supports <= d and len(supports) == len(f)]
    counts = [side_count(s, d) if supports <= d else 0 for d in DESIGNS]
    assert [d for d, n in zip(DESIGNS, counts) if n] == ds
    def remaining(tt):
        return [t for t in tt if not supports.intersection(C(t, 4))]
    mixed = 12 if ds else len(f)+minimum(remaining(MIXED), 13-len(f))
    extra = len(f)+minimum(remaining(targets(s)), max(mixed, old)-len(f))
    return len(f), len(ds), mixed, extra, conditional(list(unpaid(s)), ds), sum(counts)


@lru_cache(None)
def actions():
    return np.array([[4*j+i if transpose else 4*i+j for i in p for j in q]
                     for p, q in product(permutations(range(4)), repeat=2)
                     for transpose in (False, True)])


def canonical(s):
    # Relabel colors by order of first appearance in each transformed grid.
    a = np.frombuffer(s.encode(), dtype=np.uint8)[actions()] - 48
    b = np.argsort(np.stack([(a == i).argmax(axis=1) for i in range(3)], axis=1))
    ranks = np.column_stack([np.argsort(b), np.full(len(a), 3)])
    words = np.take_along_axis(ranks, a, axis=1).astype(np.uint8)
    return ''.join(map(str, min(map(bytes, words))))


if __name__ == '__main__':
    with (ROOT/'FanStructure.csv').open() as stream:
        rows = list(csv.DictReader(stream))
    args = [(canonical(r['grid']), int(r['extra_pairs_min'])) for r in rows]
    unique = sorted(set(args))
    print(len(unique), flush=True)
    with Pool(6) as pool:
        results = dict(zip(unique, pool.map(analyze, unique, chunksize=1)))
    counts = [Counter(), Counter()]
    with (ROOT/'FanApex.csv').open('w', newline='') as stream:
        out = csv.writer(stream, lineterminator='\n')
        out.writerow(['grid','forced_pairs','designs','mixed_min','extra_min','extra_if_12','side_assignments'])
        for r, arg in zip(rows, args):
            f, n, m, e, c, choices = results[arg]
            out.writerow([r['grid'], f, n, m, e, c, choices])
            h = counts[int(r['hole'])]
            h['designs', n] += 1
            h['mixed', m] += 1
            h['extra', e] += 1
            h['gain', e-arg[1]] += 1
            if c:
                h['conditional gain', c-int(r['extra_min_if_12_mixed'])] += 1
    print(*counts, sep='\n')
