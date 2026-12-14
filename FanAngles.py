"""Exact direction elimination for the unique-design full grids."""
import csv
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations as C, product
from math import prod
from multiprocessing import Pool
from pathlib import Path
import numpy as np
from FanApex import canonical, forced, DESIGNS

if not __debug__:
    raise RuntimeError("Enable assertions")
ROOT = Path(__file__).parent
EDGES = list(C(range(9), 2))


def tests(s):
    for i in range(8):
        line = s[4*i:4*i+4] if i < 4 else s[i-4::4]
        for j, k in C(range(4), 2):
            if line[j] == line[k]:
                yield i, j+4*(i < 4), k+4*(i < 4)


def options(s):
    design, = [d for d in DESIGNS if {tuple(sorted(t)) for t in forced(s)} <= d]
    hits = set(tests(s))
    for a, b, c, d in sorted(design):
        pairs = [(a,b,c,d), (c,d,a,b)]
        n = [sum((i,x,y) in hits for i in (u,v)) for u,v,x,y in pairs]
        if max(n) == 2:
            yield [pairs[n.index(2)]]
        else:
            yield [t for t,k in zip(pairs,n) if k == 0] + [
                (i,j,a+b-i,c+d-j) for i in (a,b) for j in (c,d)]
    for block in (range(4), range(4,8)):
        yield [(i,j,*sorted(set(block)-{i,j})) for i,j in C(block,2)]


def row(a,b,x,y):
    z = np.zeros(36, dtype=object)
    for p in (x,y):
        z[EDGES.index(tuple(sorted((a,p))))] += 1
        z[EDGES.index(tuple(sorted((b,p))))] -= 1
    return z


def forbidden(s):
    for a,b,c in C(range(9),3):
        for i,j,k in [(a,b,c),(b,c,a),(c,a,b)]:
            yield row(j,k,i,i)//2, None
    for t in C(range(9),4):
        a,b,c,d = t
        for x,y,z in [(b,c,d),(c,d,b),(d,b,c)]:
            yield (row(a,x,y,y)-row(a,x,z,z))//2, None
        if d < 8 and a < 4 <= d:
            for i,j in C(t,2):
                u = (i,j,*sorted(set(t)-{i,j}))
                yield row(*u), u
        if d == 8 and a < 4 <= c:
            for i in t[:3]:
                j,k = sorted(set(t[:3])-{i})
                if (i,j,k) not in set(tests(s)):
                    yield row(8,i,j,k), None


def reducer(s):
    basis = []
    def reduce(z):
        for i,b in basis:
            z = z-z[i]*b
        return z
    for t in tests(s):
        z = reduce(row(8,*t))
        if np.any(abs(z) == 1):
            i = next(i for i,v in enumerate(z) if abs(v) == 1)
            basis.append((i,z*z[i]))
    def encode(z):
        v = reduce(z)
        assert max(abs(v)) < 100
        return sum(int(x) << (12*i) for i,x in enumerate(v))
    return encode


def conflicts(s, groups):
    encode = reducer(s)
    lookup = {u:(i,j) for i,g in enumerate(groups) for j,u in enumerate(g)}
    target = defaultdict(set)
    for z,u in forbidden(s):
        key = encode(z)
        target[key].add(lookup.get(u))
    # A missing or singleton signed sum is allowed on either side.
    singles = [(i,j,sign*encode(row(*u))) for u,(i,j) in lookup.items()
               if len(groups[i]) > 1 for sign in (-1,1)]
    parts = defaultdict(set)
    parts[0].add(())
    for i,j,x in singles:
        parts[x].add(((i,j),))
        for k,l,y in singles:
            if k > i:
                parts[x+y].add(((i,j),(k,l)))
    bad = set()
    for z,targets in target.items():
        for x,left in parts.items():
            if x > z-x or z-x not in parts:
                continue
            for p,q in product(left,parts[z-x]):
                chosen = dict(p+q)
                if len(chosen) != len(p)+len(q):
                    continue
                for hit in targets:
                    if hit is None:
                        bad.add(tuple(sorted(chosen.items())))
                        break
                    i,j = hit
                    if i in chosen:
                        if chosen[i] != j:
                            bad.add(tuple(sorted(chosen.items())))
                    else:
                        for k in range(len(groups[i])):
                            if k != j:
                                bad.add(tuple(sorted((*chosen.items(), (i,k)))))
    small = set()
    for b in sorted(bad,key=len):
        if not any(t in small for i in range(len(b)) for t in C(b,i)):
            small.add(b)
    return small


def count(groups, bad):
    sizes = [len(g) for g in groups]
    @lru_cache(None)
    def visit(free, clauses):
        if () in clauses:
            return 0
        if not clauses:
            return prod(sizes[i] for i in free)
        i = Counter(k for c in clauses for k,v in c).most_common(1)[0][0]
        rest = free-{i}
        total = 0
        for j in range(sizes[i]):
            cs = frozenset(tuple(t for t in c if t[0] != i) for c in clauses
                           if all(k != i or v == j for k,v in c))
            total += visit(rest, cs)
        return total
    return visit(frozenset(range(len(groups))), frozenset(bad))


def analyze(s):
    g = list(options(s))
    bad = conflicts(s,g)
    base = prod(map(len,g[:12]))
    mixed = count(g[:12], [c for c in bad if all(i < 12 for i,j in c)])
    total = count(g,bad)
    assert 0 <= total <= 36*mixed <= 36*base
    print(s, len(bad), base, mixed, total, flush=True)
    return s, len(bad), base, mixed, total


if __name__ == '__main__':
    with (ROOT/'FanApex.csv').open() as stream:
        codes = [r for r in csv.DictReader(stream) if '3' not in r['grid'] and r['designs']=='1']
    reps = Counter(canonical(r['grid']) for r in codes)
    assert len(reps) == 18 and set(reps.values()) == {6}
    with Pool(5) as pool:
        results = pool.map(analyze,sorted(reps))
    for r in codes:
        assert int(r['side_assignments']) == dict((a,c) for a,b,c,d,e in results)[canonical(r['grid'])]
    with (ROOT/'FanAngles.csv').open('w',newline='') as stream:
        out = csv.writer(stream,lineterminator='\n')
        out.writerow(['pattern','conflicts','initial','mixed_pass','extended_pass'])
        out.writerows(results)
    print([sum(t[i] for t in results) for i in (2,3,4)])
