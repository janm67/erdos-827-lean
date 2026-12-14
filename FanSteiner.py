"""Exact Steiner collision and possible apex checks. Requires python-flint."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations as choose
from functools import reduce
from operator import xor
from flint import fmpz_poly

if not __debug__:
    raise RuntimeError("Enable assertions")

points = [(-8, 1), (7, 6), (8, 3), (-5, -2), (8, -1), (-7, -6), (-8, -3), (5, 2)]
ids = range(8)
blocks = {s for s in choose(ids, 4) if reduce(xor, s) == 0}


def sub(a, b):
    return a[0] - b[0], a[1] - b[1]


def mul(a, b):
    return a[0] * b[0] - a[1] * b[1], a[1] * b[0] + a[0] * b[1]


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def norm(a):
    return a[0] ** 2 + a[1] ** 2


def radius(a, b, c):
    x, y = sub(a, c), sub(b, c)
    return Fraction(norm(x) * norm(y) * norm(sub(x, y)), 4 * det(x, y) ** 2)


def collisions():
    assert len(set(points)) == 8
    assert all(det(sub(b, a), sub(c, a)) for a, b, c in choose(points, 3))
    assert all(
        det(mul(sub(a, c), sub(b, d)), mul(sub(b, c), sub(a, d)))
        for a, b, c, d in choose(points, 4)
    )
    groups = defaultdict(list)
    for t in choose(ids, 3):
        groups[radius(*(points[i] for i in t))].append(t)
    assert Counter(map(len, groups.values())) == {2: 20, 4: 4}
    pairs = defaultdict(list)
    for r, triangles in groups.items():
        for a, b in choose(triangles, 2):
            union = tuple(sorted(set(a + b)))
            pairs[union].append((tuple(sorted(set(a) & set(b))), r))
    assert not any(len(s) == 5 for s in pairs)
    assert {s for s in pairs if len(s) == 4} == blocks
    assert Counter(t for s in blocks for t in choose(s, 3)) == Counter(choose(ids, 3))
    for s in sorted(blocks):
        assert len(pairs[s]) == 1 + int(all(i ^ 4 in s for i in s))
        print(
            "".join(map(str, s)),
            ", ".join("".join(map(str, k)) + " at " + str(r) for k, r in pairs[s]),
        )
    assert Counter(
        sum(len(z) for t, z in pairs.items() if set(t) <= set(s))
        for s in choose(ids, 5)
    ) == {1: 32, 2: 24}


# For center i and completions j,k, equality of the two circumradii
# requires (A-j)(A-k) parallel to (i-j)(i-k), using complex products.
def condition(edge):
    i, j, k = (points[v] for v in edge)
    return j, k, mul(sub(i, j), sub(i, k))


def check_first(first, others, left, right):
    j, k, c = condition(first)
    dx, dy = sub(j, k)
    t = fmpz_poly([0, 1])
    v = (dx * t - dy, dy * t + dx)
    D = det(mul(v, v), c)
    N = -det(mul(v, sub(j, k)), c)
    # Apex in homogeneous coordinates (X/D,Y/D).
    X, Y = j[0] * D + v[0] * N, j[1] * D + v[1] * N

    def offset(a):
        return X - a[0] * D, Y - a[1] * D

    def forbidden(z):
        if not D % z:
            return True
        if z.degree() == 2 and z[1] ** 2 < 4 * z[0] * z[2]:
            return True
        if any(not det(offset(a), offset(b)) % z for a, b in choose(points, 2)):
            return True
        return any(
            not det(mul(offset(a), sub(b, c)), mul(offset(b), sub(a, c))) % z
            for a, b, c in choose(points, 3)
        )

    tally = Counter()
    always = 1
    for edge in others:
        a, b, w = condition(edge)
        f = det(mul(offset(a), offset(b)), w)
        if not f:
            always += 1
            continue
        for z, _ in f.factor()[1]:
            if not D % z:
                continue
            tally[tuple(map(int, z.coeffs()))] += 1
    # A point satisfying six constraints must be a common root of enough
    # nonzero polynomials. Test all such irreducible factors.
    assert always < 6
    checked = 0
    for key, count in tally.items():
        if count + always < 6:
            continue
        z = fmpz_poly(list(key))
        if forbidden(z):
            continue
        checked += 1
        radii = []
        for i in left:
            for j in right:
                a, b = offset(points[i]), offset(points[j])
                r = norm(a) * norm(b) * norm(sub(points[i], points[j]))
                d = 4 * det(a, b) ** 2
                assert d % z
                radii.append((r, d))
        sizes = [sum(not (a * d - b * c) % z for c, d in radii) for a, b in radii]
        # At least 15 entries must belong to classes of size >=5.
        assert sum(n >= 5 for n in sizes) < 15
    return checked


def apex():
    summary = Counter()
    for left in choose(ids, 4):
        if 0 not in left:
            continue
        right = tuple(i for i in ids if i not in left)
        edges = [
            (i, j, k)
            for P, Q in [(left, right), (right, left)]
            for i in P
            for j, k in choose(Q, 2)
        ]
        checked = sum(
            check_first(e, edges[n + 1 :], left, right) for n, e in enumerate(edges)
        )
        summary[left in blocks, checked] += 1
    print("Partitions by (Steiner, candidate factor tests):", summary)
    assert sum(summary.values()) == 35


if __name__ == "__main__":
    collisions()
    apex()
