"""Reproduce the 2,579-grid coverage analysis. See FanStructure.md."""

from collections import Counter
from functools import lru_cache
from itertools import combinations as C, permutations, product
from pathlib import Path
import argparse, csv
from multiprocessing import Pool

import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from FanModels import forks, cell, validate

if not __debug__:
    raise RuntimeError("Assertions required")
ROOT = Path(__file__).parent
P, Q = range(4), range(4, 8)
MIXED = [s for s in C(range(8), 5) if sum(i < 4 for i in s) in (2, 3)]
INDEX = {s: i for i, s in enumerate(C(range(8), 4))}


def symmetries():
    for a, b in product(permutations(P), permutations(Q)):
        for perm in (a + b, b + a):
            yield [INDEX[tuple(sorted(perm[x] for x in t))] for t in INDEX]


@lru_cache(None)
def actions():
    return np.array(list(symmetries()), dtype=np.uint8)


def unpaid(code):
    for t in INDEX:
        if t == tuple(P) or t == tuple(Q):
            continue
        digits = [cell(code, i, j) for i in t if i < 4 for j in t if j >= 4]
        # At most one hole, and the hole is outside the three marked colors.
        if len(set(digits)) == len(digits):
            yield t


def orbit(code):
    t = [INDEX[s] for s in unpaid(code)]
    return min(map(bytes, np.sort(actions()[:, t], axis=1)))


def rectangles(code):
    return sum(
        len({cell(code, i, j) for i in a for j in b}) == 1
        for a in C(P, 2)
        for b in C(Q, 2)
    )


def designs():
    def matchings(g):
        a, *b = g
        for x in b:
            yield ((a, x), tuple(t for t in b if t != x))

    for perm in permutations(matchings(Q)):
        yield frozenset(a + b for A, B in zip(matchings(P), perm) for a in A for b in B)


DESIGNS = list(designs())


def conditional(code):
    # Exactly 12 mixed pairs without the apex: choose a matching bijection.
    debt = tuple(unpaid(code))
    hits = {}
    for i, t in enumerate(debt):
        for u in C(t, 3):
            hits[u] = hits.get(u, 0) | (1 << i)
    lists = [set(h for h in hits.values() if h >> i & 1) for i in range(len(debt))]

    @lru_cache(None)
    def solve(mask):
        if not mask:
            return 0
        i = (mask & -mask).bit_length() - 1
        return min(1 + solve(mask & ~v) for v in lists[i])

    return 12 + min(
        solve(sum(1 << j for j, z in enumerate(debt) if z not in pattern))
        for pattern in DESIGNS
    )


def targets(code):
    return MIXED + [(*t, 8) for t in unpaid(code)]


def check_basis(code, basis):
    tt = targets(code)
    assert len(set(basis)) == len(basis)
    assert all(
        len(k) == 4 and tuple(sorted(set(k))) == k and set(k) <= set(range(9))
        for k in basis
    )
    assert all(any(set(a) <= set(b) for a in basis) for b in tt)


def formula(tt):
    keys = sorted(set(z for t in tt for z in C(t, 4)))
    cl = [[keys.index(q) + 1 for q in C(t, 4)] for t in tt]
    return keys, cl


def check_minimum(code, k):
    # A singleton target can be covered by any of its four-site subsets.
    # In a minimum-size test one can also replace a dominated column.
    keys, cl = formula(targets(code))
    sets = [{j for j, c in enumerate(cl) if i + 1 in c} for i in range(len(keys))]
    keep = [
        i + 1
        for i, a in enumerate(sets)
        if not any(a < b or a == b and i > j for j, b in enumerate(sets))
    ]
    cnf = [[x for x in c if x in keep] for c in cl]
    with Solver(name="cadical195", bootstrap_with=cnf) as solver:
        solver.append_formula(
            CardEnc.atmost(keep, k - 1, top_id=len(keys), encoding=EncType.totalizer)
        )
        assert not solver.solve(), code


def tight(code, k):
    # Include even the singleton five-site choices here, with no dominance cuts.
    tt = targets(code)
    keys, cl = formula(tt)
    n = len(keys)
    keys += tt
    for i, c in enumerate(cl):
        c.append(n + i + 1)
    with Solver(name="cadical195", bootstrap_with=cl) as solver:
        solver.append_formula(
            CardEnc.atmost(range(1, len(keys) + 1), k, encoding=EncType.totalizer)
        )
        while solver.solve():
            basis = [v for v in solver.get_model() if 0 < v <= len(keys)]
            assert len(basis) == k
            yield frozenset(keys[i - 1] for i in basis)
            solver.add_clause([-i for i in basis])


def lower_worker(item):
    code, k, extreme = item
    check_minimum(code, k)
    if extreme:
        opts = list(tight(code, k))
        assert opts
        common = frozenset.intersection(*opts)
        print("Tight", code, len(opts), sorted(common), flush=True)
        for t in opts:
            assert frozenset(a for a in t if 8 not in a) in DESIGNS
            assert all(len(a) == 4 for a in t)
        assert set(opts) == design_covers(code, k)
    return code


def design_covers(code, k):
    # Recover labeled extreme supports for each individual grid once the
    # unrestricted SAT check has established the shape of every optimum.
    found = set()

    def visit(todo, chosen):
        if not todo:
            assert len(chosen) == k
            found.add(chosen)
        elif len(chosen) < k:
            for s in C(min(todo), 3):
                visit(
                    frozenset(t for t in todo if not set(s) <= set(t)),
                    chosen | {(*s, 8)},
                )

    for design in DESIGNS:
        visit(frozenset(unpaid(code)) - design, design)
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument(
        "--summary-only",
        action="store_true",
        help="Skip SAT lower bound and tight-case verification",
    )
    args = parser.parse_args()
    inputs = (ROOT / "FanCases.txt").read_text().split()
    assert len(set(inputs)) == len(inputs) == 2594
    for s in inputs:
        validate(s)
    codes = [s for s in inputs if not list(forks(s))]
    assert len(codes) == 2579
    reps = {}
    for line in (ROOT / "FanCoverBases.txt").read_text().splitlines():
        code, *words = line.split()
        assert code in codes and orbit(code) not in reps
        basis = [tuple(map(int, t)) for t in words]
        check_basis(code, basis)
        reps[orbit(code)] = (code, len(basis), conditional(code))
    assert len(reps) == 452
    records = []
    extreme = set()
    for code in codes:
        rep, k, cond = reps[orbit(code)]
        hole = "3" in code
        rect = rectangles(code)
        extra = k + rect
        total = extra + (32 if hole else 37)
        tight_count = forced = ""
        if extra == (16 if hole else 14):
            assert rect == 0
            extreme.add(rep)
            covers = design_covers(code, k)
            tight_count = len(covers)
            common = sorted(frozenset.intersection(*covers))
            forced = " ".join("".join(map(str, t)) for t in common)
        records.append(
            [
                code,
                rep,
                int(hole),
                len(list(unpaid(code))),
                rect,
                k,
                extra,
                total,
                cond if not rect else "",
                tight_count,
                forced,
            ]
        )
    for hole in (0, 1):
        group = [t for t in records if t[2] == hole]
        print(
            "Hole",
            hole,
            "additional lower bounds",
            sorted(Counter(t[6] for t in group).items()),
        )
        print(
            "Penalty at 12 mixed pairs",
            sorted(Counter(t[8] - t[5] for t in group if not t[4]).items()),
        )
    if not args.summary_only:
        tasks = sorted(
            [(s, k, s in extreme) for s, k, _ in reps.values()], key=lambda t: not t[2]
        )
        with Pool(args.jobs) as pool:
            checked = set(pool.imap_unordered(lower_worker, tasks))
        assert len(checked) == 452
        print("Verified all 452 minima and all extreme shapes.")
    else:
        print("Using supplied cover sizes without checking minimality.")
    with (ROOT / "FanStructure.csv").open("w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(
            [
                "grid",
                "cover_representative",
                "hole",
                "apex_targets",
                "rectangles",
                "cover_minimum",
                "extra_pairs_min",
                "all_pairs_min",
                "extra_min_if_12_mixed",
                "extreme_cover_count",
                "forced_supports_at_extreme",
            ]
        )
        w.writerows(records)


if __name__ == "__main__":
    main()
