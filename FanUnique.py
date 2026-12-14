"""Finite checks for the rational apex reduction. Standard Python only."""
import csv
from collections import Counter
from itertools import combinations
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")


def hits(s):
    out = set()
    for i in range(4):
        for j,k in combinations(range(4),2):
            if s[4*i+j] == s[4*i+k]:
                out.add((i,4+j,4+k))
            if s[4*j+i] == s[4*k+i]:
                out.add((4+i,j,k))
    return out


def check(s):
    t = hits(s)
    corners = {(i,j) for i in range(4) for j in range(4,8)
               if any(v == i and j in (a,b) for v,a,b in t)
               and any(v == j and i in (a,b) for v,a,b in t)}
    # Every old vertex would create a new mixed collision or another hit.
    for v in range(8):
        assert any(v not in (i,j,k) and (v,j,k) not in t for i,j,k in t)
    if not corners:
        assert max(len({k if j == v else j for _,j,k in t if v in (j,k)})
                   for v in range(8)) == 3
        return 'three partners'
    edges = corners | {(j,k) for i,j,k in t}
    components = [{i} for i in range(8)]
    for x,y in edges:
        p = next(g for g in components if x in g)
        q = next(g for g in components if y in g)
        if p != q:
            components.remove(q)
            p.update(q)
    assert max(map(len,components)) >= 5
    if any(set(a) & set(b) for a,b in combinations(corners,2)):
        return 'intersecting corner edges'
    return 'disjoint corner edges'


if __name__ == '__main__':
    with Path(__file__).with_name('FanApex.csv').open() as f:
        rows = [r for r in csv.DictReader(f) if int(r['designs'])]
    assert len(rows) == 1074
    stats = Counter()
    for r in rows:
        s = r['grid']
        result = check(s)
        stats['hole' if '3' in s else 'full', result] += 1
        if result == 'three partners':
            print(s)
    print(stats)
    branch = [r for r in rows if '3' not in r['grid'] and r['designs']=='1']
    assert len(branch) == 108
    print(Counter(check(r['grid']) for r in branch))
