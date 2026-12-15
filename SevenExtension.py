"""Finite specialization certificate for SevenExtension.md (python-flint 0.9.0).
Run with assertions enabled. No graphical or floating point computations.
"""
from collections import Counter, defaultdict
from functools import reduce
from itertools import combinations as choose, combinations_with_replacement
from math import gcd, isqrt, lcm
import sys

from flint import (fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx,
                   nmod, nmod_mpoly_ctx, nmod_poly)

if not __debug__:
    raise RuntimeError("The certificate requires assertions")

if __name__ == "__main__" and sys.argv[1:] == ["--second"]:
    P, A, B = 998_244_353, 271, 379
    H, C, D, EX, EY = 31123, 9772, 2317, 2033, 9832
    ROT, U1, U2 = 20333, 2913, 32177
else:
    if __name__ == "__main__" and sys.argv[1:]:
        raise SystemExit("usage: python3 SevenExtension.py [--second]")
    P, A, B = 1_000_000_009, 137, 173
    H, C, D, EX, EY = 56113, 7773, 663, 3371, 7892
    ROT, U1, U2 = 17371, 6211, 73111
assert all(P % i for i in range(2, isqrt(P) + 1))
T, V = nmod_mpoly_ctx.get(("t", "v"), P).gens()
TRIPLES = list(choose(range(5), 3))
COMPARE = list(choose(range(10), 2))


def fp(x):
    return nmod(x, P)


def sub(a, b):
    return a[0]-b[0], a[1]-b[1]


def det(a, b):
    return a[0]*b[1]-a[1]*b[0]


def norm2(a):
    return a[0]*a[0]+a[1]*a[1]


def dist2(a, b):
    return norm2(sub(a, b))


def direction(x, p, q):
    a, b = sub(x, p)
    c, d = sub(x, q)
    return a*c-b*d, a*d+b*c


def shared(x, y, p, q):
    return det(direction(x, p, q), direction(y, p, q))


def radius(a, b, c):
    return dist2(a, b)*dist2(b, c)*dist2(c, a), 4*det(sub(b, a), sub(c, a))**2


def sample(k):
    """Two rational charts. k is the size of the support of the base equality."""
    def on_circle(o, u):
        x = 2*(o[0]+u*o[1])/(1+u*u)
        return x, x*u

    o = fp(1)/2, fp(H)
    pts = [(fp(0), fp(0)), (fp(1), fp(0)), on_circle(o, fp(C))]
    if k == 4:
        pts += [on_circle((o[0], -o[1]), fp(D)), (fp(EX), fp(EY))]
        other = None
    else:
        z = fp(ROT)
        c, s = (1-z*z)/(1+z*z), 2*z/(1+z*z)
        q = c*o[0]-s*o[1], s*o[0]+c*o[1]
        assert norm2(q) == norm2(o) != 0
        pts += [on_circle(q, fp(U1)), on_circle(q, fp(U2))]
        other = o[0]+q[0], o[1]+q[1]
    vals = []
    for tri in TRIPLES:
        a, b = radius(*(pts[i] for i in tri))
        assert a != 0 and b != 0
        vals.append(a/b)
    equal = [(TRIPLES[i], TRIPLES[j]) for i, j in COMPARE if vals[i] == vals[j]]
    repeat = ((0, 1, 2), (0, 1, 3) if k == 4 else (0, 3, 4))
    assert equal == [repeat]
    if k == 4:
        assert shared(*pts[:4]) == 0
    return pts, repeat, other


def equations(k, pts, repeat):
    """An equation is (triangle pair, deletions covered, polynomial, orders)."""
    sites = pts + [(T, V)]
    for left, right in choose(choose(range(6), 3), 2):
        support = set(left + right)
        omissions = set(range(k)) - support
        if 5 not in support or not omissions:
            continue
        common = set(left) & set(right)
        rest = support - common
        # The base already supplies two completions on 01 in case 4.
        if k == 4 and common == {0, 1} and rest <= {2, 3, 5}:
            continue
        orders = [0]*5
        if len(common) == 2:
            f = shared(*(sites[i] for i in sorted(common)+sorted(rest)))
            degree = 2
            if 5 in common:
                infinity = 0
                for i in support - {5}:
                    orders[i] = 1
            else:
                infinity = 1
                for i in common:
                    orders[i] = 1
        else:
            assert len(common) == 1
            a, b = radius(*(sites[i] for i in left))
            c, d = radius(*(sites[i] for i in right))
            f = a*d-b*c
            degree = 6 if 5 in common else 4
            infinity = 2
            for tri in (left, right):
                if 5 in tri:
                    for i in set(tri) - {5}:
                        orders[i] = 2
        for i in set(range(5)) - support:
            replacement = sorted(tuple(sorted(i if j == 5 else j for j in tri))
                                 for tri in (left, right))
            if tuple(replacement) == repeat:
                orders[i] = 1
        assert f.total_degree() == degree
        # Homogenize and change coordinates to (t - A*v, v, 1 - B*v).
        g = sum(c*(T-A*V)**i * V**j * (1-B*V)**(degree-i-j)
                for (i, j), c in f.to_dict().items())
        assert g.degrees()[1] == degree
        yield (left, right), omissions, g, orders+[infinity, infinity]


def projection_factors(pts):
    ii = fp(-1).sqrt()
    assert ii*ii == -1
    proj = [(x+A*y)/(1+B*y) for x, y in pts]
    proj += [(1+A*y)/(B*y) for y in (ii, -ii)]
    assert len(set(map(int, proj))) == 7
    return [nmod_poly([-a, 1], P) for a in proj]


def resultant(f, g, orders, factors):
    r = f.resultant(g, 1)
    if not r:
        return nmod_poly([], P)
    assert r.total_degree() == f.total_degree()*g.total_degree()
    coeff = [fp(0)]*(r.total_degree()+1)
    for (i, j), c in r.to_dict().items():
        assert j == 0
        coeff[i] = c
    h = nmod_poly(coeff, P)
    for l, (a, b) in zip(factors, orders):
        if a*b:
            h, rem = divmod(h, l**(a*b))
            assert not rem
    return h


def surviving_covers(k, eq, pts):
    factors = projection_factors(pts)
    pair = {}
    for i, j in choose(range(len(eq)), 2):
        _, s, f, u = eq[i]
        _, t, g, w = eq[j]
        if s <= t or t <= s:
            continue
        pair[i, j] = resultant(f, g, zip(u, w), factors)
    print("  tests, pairs, zero resultants", len(eq), len(pair),
          sum(not x for x in pair.values()))

    # Minimal covers have only indispensable members, also in every prefix.
    full = set(range(k))
    out = {}

    def visit(ids, covered, h):
        if covered == full:
            assert h.degree() > 0  # also rejects an all-zero list
            key = tuple(sorted(ids))
            monic = h * (fp(1)/h[h.degree()])
            assert key not in out or out[key] == monic
            out[key] = monic
            return
        need = min(full-covered)
        for j, (_, support, _, _) in enumerate(eq):
            if need not in support:
                continue
            if any(not (eq[i][1] - support -
                        set().union(*(eq[r][1] for r in ids if r != i))) for i in ids):
                continue
            g = h
            for i in ids:
                g = g.gcd(pair[tuple(sorted((i, j)))])
                if g.degree() == 0:
                    break
            else:
                visit(ids+[j], covered | support, g)

    visit([], set(), nmod_poly([], P))
    print("  covers by size", dict(sorted(Counter(map(len, out)).items())))
    return out


def evaluate_t(f, a, field, ring):
    """Specialize the first variable to an element of an extension field."""
    if not f:
        return ring.zero()
    cs = [field(0) for _ in range(f.degrees()[1]+1)]
    for (i, j), c in f.to_dict().items():
        cs[j] += int(c)*a**i
    return ring(cs)


def extension_points(k):
    pts, repeat, other = sample(k)
    eq = list(equations(k, pts, repeat))
    covers = surviving_covers(k, eq, pts)
    by_factor = defaultdict(list)
    for ids, h in covers.items():
        check = nmod_poly([1], P)
        for f, m in h.factor()[1]:
            check *= f**m
            by_factor[tuple(map(int, f.coeffs()))].append(ids)
        assert check == h
    print("  irreducible factors, roots", len(by_factor), sum(len(f)-1 for f in by_factor))
    pool = defaultdict(list)
    removed = 0
    for key, lists in sorted(by_factor.items()):
        deg = len(key)-1
        mod = fmpz_mod_poly_ctx(P)(list(key))
        assert mod.is_irreducible()
        field = (fq_default_ctx(modulus=mod, fq_type="FQ_NMOD") if deg > 1
                 else fq_default_ctx(P))
        ring = fq_default_poly_ctx(field)
        a = field.gen() if deg > 1 else field(-key[0])
        assert ring(list(key))(a) == 0
        indices = set().union(*lists)
        polys = {i: evaluate_t(eq[i][2], a, field, ring) for i in indices}
        # Every cover must give the same unique v above this t.
        values = [reduce(lambda x, y: x.gcd(y), (polys[i] for i in ids)).monic()
                  for ids in lists]
        assert values[0].degree() == 1 and all(g == values[0] for g in values)
        b = -values[0][0]
        assert 1-B*b != 0
        x, y = (a-A*b)/(1-B*b), b/(1-B*b)
        grads = {i: tuple(evaluate_t(eq[i][2].derivative(j), a, field, ring)(b)
                          for j in (0, 1)) for i in indices}

        def transverse(ids):
            return any(det(grads[i], grads[j]) != 0 for i, j in choose(ids, 2))

        if other is not None and (x, y) == tuple(field(int(z)) for z in other):
            # The second intersection of the two original circles is forbidden.
            # In each cover, two transverse equations hold there identically.
            assert deg == 1
            for ids in lists:
                forced = []
                for i in ids:
                    left, right = map(set, eq[i][0])
                    c, d = {0, 1, 2, 5}, {0, 3, 4, 5}
                    if (left <= c and right <= d) or (left <= d and right <= c):
                        forced.append(i)
                assert transverse(forced)
            removed += 1
            continue
        # A common transverse pair prevents distinct sites from coalescing.
        assert transverse(set.intersection(*map(set, lists)))
        vals = [list(map(int, z.to_list())) for z in (x, y)]
        assert all(ring(v)(a) == z for v, z in zip(vals, (x, y)))
        pool[deg].append((key, vals))
    assert removed == (1 if k == 5 else 0)
    print("  removed, vertices", removed, sum(d*len(lst) for d, lst in pool.items()))
    return pts, pool


def has_repeat(sites):
    """Both the squared-radius test and the stronger shared-side test are
    necessary after reduction. Neither requires division at the sample.
    """
    vals = [radius(*(sites[i] for i in tri)) for tri in TRIPLES]
    for i, j in COMPARE:
        a, b = vals[i]
        c, d = vals[j]
        if a*d != b*c:
            continue
        x, y = set(TRIPLES[i]), set(TRIPLES[j])
        if len(x & y) == 1 or shared(*(sites[r] for r in sorted(x & y)+sorted(x ^ y))) == 0:
            return True
    return False


def has_cycle(sites):
    """All 30 directed cycles on three disjoint pairs, up to cyclic shift."""
    pairs = list(choose(range(6), 2))
    count = 0
    for a in pairs:
        if 0 not in a:
            continue
        for b in pairs:
            if set(a) & set(b):
                continue
            c = tuple(sorted(set(range(6))-set(a)-set(b)))
            count += 1
            if all(shared(*(sites[h] for h in p+q)) == 0
                   for p, q in ((a, b), (b, c), (c, a))):
                return True
    assert count == 30
    return False


def graph(k):
    print("Support size", k, flush=True)
    pts, pool = extension_points(k)
    # Vertices of this smaller graph are Frobenius orbits. A loop means two
    # different roots of the same irreducible polynomial could be compatible.
    adj = defaultdict(set)
    checked = 0
    hits = 0
    edges = 0
    covered = 0
    for a, b in combinations_with_replacement(sorted(pool), 2):
        m, n = lcm(a, b), gcd(a, b)
        field = fq_default_ctx(P, m, fq_type="FQ_NMOD") if m > 1 else fq_default_ctx(P)
        ring = fq_default_poly_ctx(field)
        base = [(field(int(x)), field(int(y))) for x, y in pts]

        def embeddings(d):
            out = []
            for key, vals in pool[d]:
                f = ring(list(key))
                root = f.roots()[0][0]
                orbit = [root**(P**i) for i in range(d)]
                assert all(f(w) == 0 for w in orbit)
                assert all(u != v for u, v in choose(orbit, 2))
                out.append([tuple(ring(cs)(w) for cs in vals) for w in orbit])
            return out

        left = embeddings(a)
        right = left if a == b else embeddings(b)
        for i, ys in enumerate(left):
            for j, zs in enumerate(right):
                if a == b and j < i:
                    continue
                same = (a, i) == (b, j)
                for h in range(n):
                    if same and h == 0:
                        continue
                    u, v = ys[0], zs[h]
                    assert u != v
                    checked += 1
                    # Count ordered pairs, allowing both orientations across orbits.
                    covered += m if same else 2*m
                    if all(has_repeat((*tri, u, v)) for tri in choose(base, 3)):
                        assert not has_cycle(base+[u])
                        assert not has_cycle(base+[v])
                        hits += 1
                        edges += m if same else 2*m
                        adj[a, i].add((b, j))
                        adj[b, j].add((a, i))

    size = sum(d*len(lst) for d, lst in pool.items())
    assert covered == size*(size-1)
    assert edges % 2 == 0
    # A triangle cannot use two roots above one orbit, or three distinct orbits.
    for u, neighbors in adj.items():
        if u in neighbors:
            assert u[0] == 2 and neighbors == {u}
        for v in neighbors - {u}:
            assert not (neighbors & adj[v])
    print("  representative comparisons, compatible", checked, hits)
    print("  distinct unordered pairs, compatible", covered//2, edges//2)
    print("  orbit graph edges", sorted((i, j) for i in adj for j in adj[i] if i <= j))
    print("  no triangle, no cyclic six-site extension", flush=True)
    return size, edges//2


if __name__ == "__main__":
    print("Prime", P)
    assert graph(4) == (483, 29)
    assert graph(5) == (98, 5)
