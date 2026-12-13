"""Generate exact real polynomial systems for the local Erdos 827 grid.

Python 3.10+ and z3-solver. Run python FanModels.py --help.
Digits 0,1,2 name increasing squared radii, 3 is the missing cell.
Sites 0..3 index rows, 4..7 columns, and 8 is the apex.
These are necessary local conditions for the two-block branch, without
the marked pair or the other 26 sites of the original configuration.
"""

import argparse
from itertools import combinations, permutations
from pathlib import Path
import z3

C = combinations


def cell(s, i, j):
    return s[4 * min(i, j) + max(i, j) - 4]


def forks(s):
    """Match both orientations of FanPolynomial.overlapping."""
    for start in (0, 4):
        rows = range(start, start + 4)
        cols = range(4 - start, 8 - start)
        for x, y in C(cols, 2):
            u, v = [h for h in cols if h not in (x, y)]
            if x > u:
                continue
            hits = [h for h in rows if cell(s, h, x) == cell(s, h, y) != '3'
                    and cell(s, h, u) == cell(s, h, v) != '3']
            for i, j, k in permutations(hits, 3):
                if cell(s, i, x) == cell(s, j, x) and cell(s, k, u) == cell(s, j, u):
                    yield i, j, k, x, y, u, v


def validate(s):
    if (len(s) != 16 or set(s) - set("0123") or s.count('3') > 1
            or min(s.count(c) for c in "012") < 5):
        raise ValueError(s)
    for h in range(4):
        for line in (s[4*h:4*h+4], s[h::4]):
            if any(line.count(c) > 2 for c in '012'):
                raise ValueError(s)


def system(s, base_only=False, centers=False):
    """QF_NRA constraints. A similarity sets the apex to zero and one site to (1,0)."""
    validate(s)
    F = list(forks(s))
    pivot = F[0][1] if F else 0
    q = z3.SolverFor('QF_NRA')
    P = [z3.Reals(f'x{i} y{i}') for i in range(8)] + [(0, 0)]
    P[pivot] = (1, 0)
    R = z3.Reals('r s t')
    q.add(R[0] > 0, R[0] < R[1], R[1] < R[2])
    if F:
        q.add(P[F[0][0]][1] > 0)  # reflection across the x-axis
    else:
        q.add(P[1][1] > 0)

    def diff(i, j):
        return P[i][0] - P[j][0], P[i][1] - P[j][1]

    def dot(i, j, k=8):
        x, y = diff(i, k)
        u, v = diff(j, k)
        return x*u + y*v

    def area(i, j, k):
        x, y = diff(j, i)
        u, v = diff(k, i)
        return x*v - y*u

    def pair(i, j, x, y):
        return dot(i, j, x)*area(i, j, y) + dot(i, j, y)*area(i, j, x) == 0

    def edge(i, j, r):
        return dot(i, i)*dot(j, j)*dot(i, i, j) == 4*r*area(8, i, j)*area(8, i, j)

    def noncyclic(i, j, k, l):
        return (dot(j, j, i)*area(i, k, l) - dot(k, k, i)*area(i, j, l)
                + dot(l, l, i)*area(i, j, k)) != 0

    if base_only and not F:
        raise ValueError("The reduced model needs an overlapping fork")
    live = set(range(9)) if not base_only else {8, *F[0]}
    for tri in C(sorted(live), 3):
        q.add(area(*tri) != 0)
    for quad in C(sorted(live), 4):
        q.add(noncyclic(*quad))

    # For every pair, including forbidden radii, introduce the unique
    # intersection of the perpendicular bisectors. Repeated incidences
    # let us eliminate centers and sites using midpoint identities.
    center = {}
    if centers:
        for i, j, k, x, y, u, v in F:
            for d, e, f, g in [(x, y, i, j), (u, v, k, j)]:
                P[e] = tuple(P[f][h]+P[g][h]-P[d][h] for h in (0,1))
                q.add(*[z3.Real(f'{name}{e}') == P[e][h]
                        for h, name in enumerate('xy')])
        def middle(i, j):
            key = tuple(sorted((i, j)))
            if key not in center:
                if i > j:
                    return middle(j, i)
                center[key] = z3.Reals(f'U{i}_{j} V{i}_{j}')
            return center[key]

    for i, j in C(sorted(live - {8}), 2):
        c = cell(s, i, j) if i < 4 <= j else '3'
        if centers:
            U, V = middle(i, j)
            for h in (i, j):
                q.add(2*(U*P[h][0]+V*P[h][1]) == dot(h, h))
            if c == '3':
                q.add(*[U*U+V*V != r for r in R])
            else:
                q.add(U*U+V*V == R[int(c)])
            continue
        if c == '3':
            for r in R:
                q.add(z3.Not(edge(i, j, r)))
        else:
            q.add(edge(i, j, R[int(c)]))

    for start in (0, 4):
        block = sorted(set(range(start, start+4)) & live)
        other = sorted(live - set(block) - {8})
        if len(block) == 4:
            q.add(z3.Or([pair(i, j, *sorted(set(block)-{i, j})) for i, j in C(block, 2)]))
        for i in block:
            for x, y in C(other, 2):
                if cell(s, i, x) == cell(s, i, y) != '3':
                    if centers:
                        q.add(*[middle(i,x)[h]+middle(i,y)[h] == P[i][h] for h in (0,1)])
                    else:
                        q.add(pair(8, i, x, y))

    for i, j, k, x, y, u, v in F:
        if not set((i,j,k,x,y,u,v)) <= live:
            continue
        q.add(dot(i,j) == dot(k,j), dot(i,k) == dot(k,j))
        # Theorem fourthRadius. Three internal edges and the opposite
        # triangle share a radius distinct from the three grid colors.
        four = z3.Real(f'fourth_{i}_{j}_{k}')
        q.add(four > 0, *[four != r for r in R])
        for h1, h2 in C((i, j, k), 2):
            if centers:
                U, V = middle(h1, h2)
                q.add(U*U + V*V == four)
            else:
                q.add(edge(h1, h2, four))
        q.add(dot(i,i,j)*dot(i,i,k)*dot(j,j,k) == 4*four*area(i,j,k)*area(i,j,k))
        for h in (0,1):
            q.add(P[x][h]+P[y][h] == P[i][h]+P[j][h],
                  P[u][h]+P[v][h] == P[k][h]+P[j][h])
    return q


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cases', type=Path, default=Path(__file__).with_name('FanCases.txt'))
    parser.add_argument('--case', help='one 16-digit grid instead of the list')
    parser.add_argument('--forks', action='store_true', help='only the overlapping patterns')
    parser.add_argument('--base-only', action='store_true', help='relax by dropping the unused ninth site')
    parser.add_argument('--centers', action='store_true', help='use bisector variables and quadratic radius equations')
    parser.add_argument('--export', type=Path, help='write one SMT-LIB file per case')
    parser.add_argument('--timeout-ms', type=int, default=0, help='solve each case with this time limit, 0 only builds')
    args = parser.parse_args()
    cases = [args.case] if args.case else args.cases.read_text().split()
    if args.export:
        args.export.mkdir(exist_ok=True, parents=True)
    total = hits = 0
    for s in cases:
        F = list(forks(s))
        if (args.forks or args.base_only) and not F:
            continue
        q = system(s, args.base_only, args.centers)
        total += 1
        hits += bool(F)
        if args.export:
            path = args.export / (s + ('.centers' if args.centers else '') + ('.base' if args.base_only else '') + '.smt2')
            path.write_text('(set-logic QF_NRA)\n' + q.sexpr() + '\n(check-sat)\n')
        if args.timeout_ms > 0:
            q.set(timeout=args.timeout_ms)
            result = q.check()
            print(s, result, q.reason_unknown() if result == z3.unknown else '', flush=True)
            if result == z3.sat:
                print(q.model())
    print('Models', total, 'with overlapping rectangles', hits)


if __name__ == '__main__':
    main()
