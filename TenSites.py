"""Exact verifier for TenSites.md. Run python3 TenSites.py [--second|--example].
Requires python-flint 0.9.0. All polynomial computations are over finite fields.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations as choose
from math import isqrt, prod
import sys

from flint import fq_default_ctx, fq_default_poly_ctx, nmod, nmod_mpoly_ctx, nmod_poly

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
EXAMPLE = __name__ == "__main__" and sys.argv[1:] == ["--example"]
if EXAMPLE:
    P, A, B = 1_000_000_009, 137, 173
    INPUT = (291087696, 369428346, 257526493, 307856955)
elif __name__ == "__main__" and sys.argv[1:] == ["--second"]:
    P, A, B = 998_244_353, 271, 379
    INPUT = (991, 12071, 3517, 8231)
elif __name__ != "__main__" or not sys.argv[1:]:
    P, A, B = 1_000_000_009, 137, 173
    INPUT = (1427, 31513, 13711, 409)
else:
    raise SystemExit("usage: python3 TenSites.py [--second|--example]")

assert all(P % i for i in range(2, isqrt(P)+1))
T, V = nmod_mpoly_ctx.get(("t", "v"), P).gens()
PARAMS = [nmod(x, P) for x in INPUT]
SQUARES = [x*x for x in PARAMS]
TRIS = list(choose(range(5), 3))
PAIRS = list(choose(TRIS, 2))
SINGLE = [(u, v) for u, v in PAIRS if len(set(u+v)) == 5]
assert len(SINGLE) == 15


def score(a, b, c):
    return (1+a*b)*(1+b*c)*(1+c*a)/(a*b*c)


def scores(points):
    return [score(*q) for q in choose(points, 3)]


def private_counts(mag):
    # Private-site comparisons. Count their positive roots by Vieta.
    good = [0]*4
    for i, x in enumerate(mag):
        for j, y in enumerate(mag):
            if i == j:
                continue
            old = score(x, *(z for k, z in enumerate(mag) if k not in (i, j)))
            lead = 1+x*y
            linear = lead*(x+y)/(x*y)-old
            const = lead/(x*y)
            discr = linear*linear-4*lead*const
            assert discr != 0
            good[i] += int(discr > 0 and linear < 0)
    return good


def check_example():
    q = Fraction
    mag = [q(2), q(8, 5), q(3), q(10, 9), q(4)]
    a, b, c, d, e = mag
    if EXAMPLE:
        assert all(t*t*q.denominator == q.numerator
                   for t, q in zip(PARAMS, mag[:4]))
        assert 5*PARAMS[1] == 6*PARAMS[3]
    assert 1 < d < b < a < c < e
    assert score(a, b, c) == score(a, d, e) == q(1421, 80)
    assert sum(private_counts(mag[:4])) == 10
    print("Example, admissible fifth squared parameters", 23)
    # Strict inequalities persist near these centers. Use algebraically
    # independent coordinates within the neighborhoods for the rank-four claim.
    for n, center in zip(range(19, 28, 2), [
            ("1/5", "1/3", "1/2", "4"), ("1/5", "1/4", "1/3", "2"),
            ("1/5", "1/2", "3", "4"), ("1/6", "1/5", "1/4", "2"),
            ("1/5", "1/4", "1/3", "1/2")]):
        good = private_counts(list(map(q, center)))
        assert 3+2*sum(good) == n
        print("Neighborhood", n, "edges, private counts", good)
    for n in (8, 9, 10):
        pts = [x for x in mag for _ in range(2)][:n]
        tests = [len(set(scores(t))) for t in choose(pts, 5)]
        assert max(tests) < 10
        print("Example", n, "sites,", len(tests), "five-sets, all with repeats")


def moving(tri):
    """X times the score of a triple in the extended list of squared parameters."""
    i, j, k = tri
    a, b = SQUARES[i], SQUARES[j]
    if k < 4:
        return score(a, b, SQUARES[k])*V
    return (1+a*b)*(1+a*V)*(1+b*V)/(a*b)


def univariate(expr, j):
    coeff = [0]*(expr.total_degree()+1)
    for index, value in expr.to_dict().items():
        assert index[1-j] == 0
        coeff[index[j]] = value
    return nmod_poly(coeff, P)


def tie_polynomials():
    polys = {}
    for pair in SINGLE:
        u, v = pair
        q = univariate(moving(u)-moving(v), 1)
        assert q.degree() == 2
        polys[pair] = q
    return polys


def on_curve(polys):
    """Every candidate for a fifth distinct squared parameter has degree <= 2."""
    for x, y in choose(scores(SQUARES), 2):
        assert x != y
    lines = [nmod_poly([-1, prod(tri)], P) for tri in choose(SQUARES, 3)]
    q = prod(polys.values())
    g = prod(lines)*q
    assert g.degree() == 34 and g.gcd(g.derivative()).degree() == 0
    assert g(0) != 0 and all(g(x) != 0 for x in SQUARES)
    # Product-one exclusions on signed quadruples with repeated labels.
    signed = [a for a in SQUARES for _ in range(2)]
    for tri in choose(signed, 3):
        assert q(1/prod(tri)) != 0
    for pair in choose(signed, 2):
        assert q.gcd(nmod_poly([-1, 0, prod(pair)], P)).degree() == 0
    if EXAMPLE:
        assert g(4) == 0

    field = fq_default_ctx(P, 2)
    ring = fq_default_poly_ctx(field)
    base = [field(int(x)) for x in SQUARES]
    h = ring(list(map(int, g.coeffs())))
    roots = [r for r, _ in h.roots()]
    assert len(roots) == 34 and all(h(r) == 0 for r in roots)
    assert all(x != y for x, y in choose(roots, 2))

    def repeated(five):
        return any(x == y for x, y in choose(scores(five), 2))

    counts = Counter(sum(repeated((*tri, x, y)) for tri in choose(base, 3))
                     for x, y in choose(roots, 2))
    print("Pairs by number of three-site choices giving a repeat", dict(sorted(counts.items())))
    assert sum(counts.values()) == 561 and counts[4] == 0


def sub(a, b):
    return a[0]-b[0], a[1]-b[1]


def det(a, b):
    return a[0]*b[1]-a[1]*b[0]


def dist2(a, b):
    u, v = sub(a, b)
    return u*u+v*v


def radius(a, b, c):
    return dist2(a, b)*dist2(b, c)*dist2(c, a), 4*det(sub(b, a), sub(c, a))**2


def shared(x, y, p, q):
    def direction(z):
        a, b = sub(z, p)
        c, d = sub(z, q)
        return a*c-b*d, a*d+b*c
    return det(direction(x), direction(y))


def project(x):
    return (x*x+A)/(x+B)


def base_factors():
    ii = nmod(-1, P).sqrt()
    assert ii*ii == -1
    pts = [project(x) for x in PARAMS+[-x for x in PARAMS]]
    pts += [(1+A*y)/(B*y) for y in (ii, -ii)]
    assert len(set(map(int, pts))) == 10
    return [nmod_poly([-x, 1], P) for x in pts]


def projected_quartics(polys, factors):
    """Project the four curve points belonging to each one-vertex equality."""
    out = {}
    all_roots = prod(factors)
    for pair, q in polys.items():
        h = sum(q[i]*V**(2*i) for i in range(3))
        r = univariate(h.resultant((V+B)*T-V*V-A, 1), 0)
        assert r.degree() == 4
        all_roots *= r
        out[pair] = r
    assert all_roots.gcd(all_roots.derivative()).degree() == 0
    return out


def witnesses(mask):
    """One sign per parameter. The variable site has index 4.
    Orders refer to eight signed base points and the two circular points.
    """
    ids = [i+4*((mask >> i) & 1) for i in range(4)]
    both = PARAMS+[-s for s in PARAMS]
    sites = [(both[i], 1/both[i]) for i in ids]+[(T, V)]
    for left, right in PAIRS:
        support = set(left+right)
        if 4 not in support:
            continue
        common = set(left) & set(right)
        orders = [0]*8
        if len(common) == 2:
            f = shared(*(sites[i] for i in sorted(common)+sorted(support-common)))
            degree = 2
            infinity = 0 if 4 in common else 1
            for i in support-{4}:
                h = ids[i]
                # For a variable completion, the opposite of the other
                # completion always gives a repeat on the hyperbola.
                orders[h if 4 in common or i in common else (h+4) % 8] = 1
        else:
            assert len(common) == 1
            a, b = radius(*(sites[i] for i in left))
            c, d = radius(*(sites[i] for i in right))
            f = a*d-b*c
            infinity = 2
            degree = 6 if 4 in common else 4
            for tri in (left, right):
                if 4 in tri:
                    for i in set(tri)-{4}:
                        orders[ids[i]] = 2
        assert f.total_degree() == degree
        g = sum(c*(T-A*V)**i * V**j * (1-B*V)**(degree-i-j)
                for (i, j), c in f.to_dict().items())
        assert g.degrees()[1] == degree
        yield (left, right), g, orders+[infinity, infinity]


def residuals(mask, factors, quartics):
    one, two = list(witnesses(mask)), list(witnesses(mask ^ 15))
    assert len(one) == len(two) == 39
    for i, f, u in one:
        for j, g, w in two:
            r = univariate(f.resultant(g, 1), 0)
            assert r.degree() == f.total_degree()*g.total_degree()
            for l, a, b in zip(factors, u, w):
                if a*b:
                    r, rem = divmod(r, l**(a*b))
                    assert not rem
            if i == j and i in quartics:
                r, rem = divmod(r, quartics[i])
                assert not rem
            yield r


def off_curve(polys):
    factors = base_factors()
    quartics = projected_quartics(polys, factors)
    running = None
    for mask in (0, 3, 5, 6):
        group = prod(residuals(mask, factors, quartics))
        assert group.degree() == 8616
        running = group if running is None else running.gcd(group)
        print("Sign masks", mask, mask ^ 15, "product degree", group.degree(),
              "running gcd degree", running.degree())
    assert running.degree() == 0


if __name__ == "__main__":
    print("Prime", P, "parameters", INPUT, "projection", (A, B))
    check_example()
    tests = tie_polynomials()
    on_curve(tests)
    off_curve(tests)
