"""Exact specialization for TwoPairs.md. Run python3 TwoPairs.py with
python-flint 0.9.0 and SevenExtension.py in the same directory.
"""

from collections import Counter, defaultdict
from functools import reduce
from itertools import combinations as choose, combinations_with_replacement, product
from math import gcd, isqrt, lcm
import sys

from flint import (
    fmpz_mod_poly_ctx,
    fq_default_ctx,
    fq_default_poly_ctx,
    nmod,
    nmod_poly,
    nmod_mpoly_ctx,
)
from SevenExtension import (
    TRIPLES,
    COMPARE,
    sub,
    det,
    dist2,
    direction,
    shared,
    radius,
    evaluate_t,
)

if not __debug__:
    raise RuntimeError("The certificate requires assertions")

if __name__ == "__main__" and sys.argv[1:] == ["--second"]:
    P, A, B = 998_244_353, 271, 379
    PARAMS = (239, 13719, 911, 5002)
    FIFTH_INPUT = (239, 13719, 911, 5020)
else:
    if __name__ == "__main__" and sys.argv[1:]:
        raise SystemExit("usage: python3 TwoPairs.py [--second]")
    P, A, B = 1_000_000_009, 137, 173
    PARAMS = (1427, 31513, 13711, 413)
    FIFTH_INPUT = (1427, 31513, 13711, 437)

assert all(P % i for i in range(2, isqrt(P) + 1))
T, V = nmod_mpoly_ctx.get(("t", "v"), P).gens()


def fp(x):
    return nmod(x, P)


def resultant(f, g, orders, factors):
    """Eliminate v with full projected degree, then remove forced roots."""
    r = f.resultant(g, 1)
    if not r:
        return nmod_poly([], P)
    degree = f.total_degree() * g.total_degree()
    assert r.degrees() == (degree, 0)
    coeffs = r.to_dict()
    h = nmod_poly([coeffs.get((i, 0), 0) for i in range(degree + 1)], P)
    for (a, b), l in zip(orders, factors, strict=True):
        if a * b:
            h, rem = divmod(h, l ** (a * b))
            assert not rem
    return h


def sample():
    p = [fp(x) for x in PARAMS]
    return [(x, 1 / x) for x in p + [-p[0], -p[1]]]


choose4 = [set((i, j, 2, 3)) for i, j in product((0, 4), (1, 5))]


def label(i, one_pair):
    if i == 4 or (i == 5 and not one_pair):
        return i - 4
    return i


def equations(pts, quartets, one_pair=False, common_four=False):
    Y = 6
    sites = pts + [(T, V)]
    out = {}
    for L, R in choose(choose(range(7), 3), 2):
        X = set(L + R)
        if Y not in X:
            continue
        X.remove(Y)
        masks = {k for k, q in enumerate(quartets) if X <= q}
        if not masks:
            continue
        common = set(L) & set(R)
        van = [0] * 6
        if len(common) == 2:
            rest = set(L) ^ set(R)
            if Y in rest and next(iter(rest - {Y})) in ((0, 4) if one_pair else (0, 1, 4, 5)):
                continue
            f = shared(*(sites[i] for i in sorted(common) + sorted(rest)))
            deg = 2
            inf = 0 if Y in common else 1
            for i in (X if not inf else common):
                van[i] = 1
        else:
            assert len(common) == 1
            a, b = radius(*(sites[i] for i in L))
            c, d = radius(*(sites[i] for i in R))
            f = a * d - b * c
            inf = 2
            deg = 6 if Y in common else 4
            for tri in (L, R):
                if Y in tri:
                    for i in set(tri) - {Y}:
                        van[i] = 2
        assert f.total_degree() == deg
        g = sum(
            c * (T - A * V) ** i * V**j * (1 - B * V) ** (deg - i - j)
            for (i, j), c in f.to_dict().items()
        )
        assert g.degrees()[1] == deg
        # Identify sign variants of a fixed triangle by the hyperbola formula.
        g = g * (fp(1) / g.coeffs()[0])
        key = (L, R)
        if len(common) == 1 and Y not in common:
            fixed, moving = (L, R) if Y in R else (R, L)
            key = ("P", tuple(sorted(label(i, one_pair) for i in fixed)), moving)
            if common_four and not set(fixed) & {0, 4}:
                key = ("P", "four", moving)
        if key in out:
            assert g == out[key][2]
            assert van + [inf] * 2 == out[key][3]
            out[key][1].update(masks)
        else:
            out[key] = ((L, R), masks, g, van + [inf] * 2)
    return list(out.values())


def proj(pts):
    ii = fp(-1).sqrt()
    ts = [(x + A * y) / (1 + B * y) for x, y in pts] + [(1 + A * y) / (B * y) for y in (ii, -ii)]
    assert len(set(map(int, ts))) == 8
    return [nmod_poly([-a, 1], P) for a in ts]


def surviving_covers(k, eq, pts, one_pair=False):
    factors = proj(pts)
    pair = {}
    for i, j in choose(range(len(eq)), 2):
        _, s, f, u = eq[i]
        _, t, g, w = eq[j]
        if s <= t or t <= s:
            continue
        pair[i, j] = resultant(f, g, zip(u, w), factors)
    if not one_pair:
        assert all(pair.values())
    print(
        "  tests, pairs, zero resultants", len(eq), len(pair), sum(not x for x in pair.values())
    )

    # Minimal covers have only indispensable members, also in every prefix.
    full = set(range(k))
    out = {}

    def visit(ids, covered, h):
        if covered == full:
            assert h.degree() > 0  # also rejects an all-zero list
            key = tuple(sorted(ids))
            monic = h * (fp(1) / h[h.degree()])
            assert key not in out or out[key] == monic
            out[key] = monic
            return
        need = min(full - covered)
        for j, (_, support, _, _) in enumerate(eq):
            if need not in support:
                continue
            if any(
                not (eq[i][1] - support - set().union(*(eq[r][1] for r in ids if r != i)))
                for i in ids
            ):
                continue
            g = h
            for i in ids:
                g = g.gcd(pair[tuple(sorted((i, j)))])
                if g.degree() == 0:
                    break
            else:
                visit(ids + [j], covered | support, g)

    visit([], set(), nmod_poly([], P))
    print("  covers by size", dict(sorted(Counter(map(len, out)).items())))
    return out


def three_completions(witnesses):
    # Three distinct triangles on a side cannot have one radius.
    for e, f in choose(witnesses, 2):
        triangles = set(e + f)
        if len(triangles) == 3 and len(set.intersection(*map(set, triangles))) == 2:
            return True
    return False


def chart_projection(pts):
    # Ycd matching both Yab and Ya(-b) implies Y=P(s).
    # In this resultant V denotes s, not the second projection coordinate.
    a, b, c, d = [x * x for x, _ in pts[:4]]

    def score(i, j):
        return (1 + i * j) * (1 + i * V**2) * (1 + j * V**2) / (i * j)

    r = (score(a, b) - score(c, d)).resultant(V**2 + A - T * (V + B), 1)
    assert r.degrees() == (4, 0)
    return nmod_poly([r.to_dict().get((i, 0), 0) for i in range(5)], P)


def has_repeat_four(p):
    vals = [radius(*t) for t in choose(p, 3)]
    return any(a * d == b * c for (a, b), (c, d) in choose(vals, 2))


def candidates():
    pts = sample()
    for tri in choose(pts, 3):
        a, b = radius(*tri)
        assert a != 0 and b != 0
    assert all(not has_repeat_four([pts[i] for i in q]) for q in choose4)
    ex = equations(pts, choose4)
    assert [k for k, s, _, _ in ex if len(s) == 4] == [
        ((0, 1, 2), (2, 3, 6)),
        ((0, 1, 3), (2, 3, 6)),
    ]
    print(
        "  counts by number of quartets",
        dict(sorted(Counter(len(s) for _, s, _, _ in ex).items())),
    )
    eq = [a for a in ex if len(a[1]) < 4]
    co = surviving_covers(4, eq, pts)
    by_factor = defaultdict(list)
    rejected = refined = 0
    for ids, h in co.items():
        w = [eq[i][0] for i in ids]
        if three_completions(w):
            rejected += 1
            continue
        if ((0, 1, 6), (2, 3, 6)) in w and ((0, 5, 6), (2, 3, 6)) in w:
            h = h.gcd(chart_projection(pts))
            refined += 1
        for f, m in h.factor()[1]:
            by_factor[tuple(map(int, f.coeffs()))].append(ids)
    print("  covers rejected for three completions, refined on chart", rejected, refined)
    print("  projected roots", sum(len(f) - 1 for f in by_factor))
    return eq, by_factor


def field_for(key):
    mod = fmpz_mod_poly_ctx(P)(list(key))
    return fq_default_ctx(modulus=mod, fq_type="FQ_NMOD") if len(key) > 2 else fq_default_ctx(P)


def cross_points(pts):
    c, d = pts[2:4]
    l, m = sub(c, d)
    j = fp(-1).sqrt()
    for i in (j, -j):
        z = ((c[0] + d[0] - i * m) / 2, (c[1] + d[1] + i * l) / 2)
        assert dist2(c, z) == dist2(d, z) == 0
        yield z


def forced_cross(w):
    # Both norms vanish. If the third site is the same in both
    # triangles, the complex product for completions c,d also vanishes.
    return all(6 in t and len(set(t) & {2, 3}) == 1 for t in w) and {2, 3} <= set(w[0] + w[1])


def forced_mate(w, j, one_pair):
    def labels(tri):
        return sorted(j if r == 6 else label(r, one_pair) for r in tri)

    return labels(w[0]) == labels(w[1])


def verify(pts, eq, by_factor, one_pair=False):
    pool = defaultdict(list)
    special = Counter()
    for key, lists in sorted(by_factor.items()):
        deg = len(key) - 1
        field = field_for(key)
        ring = fq_default_poly_ctx(field)
        a = field.gen() if deg > 1 else field(-key[0])
        indices = set().union(*lists)
        polys = {i: evaluate_t(eq[i][2], a, field, ring) for i in indices}
        values = [reduce(lambda x, y: x.gcd(y), (polys[i] for i in ids)).monic() for ids in lists]
        assert values[0].degree() == 1 and all(g == values[0] for g in values)
        b = -values[0][0]
        assert 1 - B * b != 0
        x, y = (a - A * b) / (1 - B * b), b / (1 - B * b)
        grads = {
            i: tuple(evaluate_t(eq[i][2].derivative(j), a, field, ring)(b) for j in (0, 1))
            for i in indices
        }

        def transverse(ids):
            return any(det(grads[i], grads[j]) != 0 for i, j in choose(ids, 2))

        def embed(w):
            return tuple(field(int(z)) for z in w)

        if not one_pair and (x, y) in map(embed, cross_points(pts)):
            assert deg == 1 and all(
                transverse([i for i in ids if forced_cross(eq[i][0])]) for ids in lists
            )
            special["nonreal"] += 1
            continue
        mates = [j for j in ((1, 2, 3, 5) if one_pair else (2, 3)) if (-x, -y) == embed(pts[j])]
        if mates:
            assert deg == 1 and all(
                transverse([i for i in ids if forced_mate(eq[i][0], mates[0], one_pair)])
                for ids in lists
            )
            special["mate"] += 1
            continue
        assert transverse(set.intersection(*map(set, lists)))
        vals = [list(map(int, z.to_list())) for z in (x, y)]
        pool[deg].append((key, vals))
    print("  removed by transverse comparison", dict(sorted(special.items())))
    print("  orbits by degree", {d: len(pool[d]) for d in sorted(pool)})
    return pool


def has_repeat(sites):
    """Both the squared-radius test and the stronger shared-side test are
    necessary after reduction. Neither requires division at the sample.
    """
    vals = [radius(*(sites[i] for i in tri)) for tri in TRIPLES]
    for i, j in COMPARE:
        a, b = vals[i]
        c, d = vals[j]
        if a * d != b * c:
            continue
        x, y = set(TRIPLES[i]), set(TRIPLES[j])
        if len(x & y) == 1 or shared(*(sites[r] for r in sorted(x & y) + sorted(x ^ y))) == 0:
            return True
    return False


def graph(pts, pool, one_pair=False):
    size = sum(d * len(v) for d, v in pool.items())
    print("  candidates", size, flush=True)
    checked = 0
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
                orbit = [root ** (P**i) for i in range(d)]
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
                    covered += m if same else 2 * m
                    if all(has_repeat((*tri, u, v)) for tri in choose(base, 3)):
                        assert u[0] + v[0] == u[1] + v[1] == 0
                        edges += m if same else 2 * m
    assert covered == size * (size - 1) and edges % 2 == 0
    print("  unordered pairs, shifts tested", covered // 2, checked)
    if one_pair:
        assert edges == 0
    print("  passing pairs (all opposite in the residue field)", edges // 2)


def centers(pts):
    a, b, c, d, _, _ = pts
    for z in [c, d]:
        r, s = radius(a, b, z)
        q = (r / s / dist2(c, d) - 1 / fp(4)).sqrt()
        assert q * q == r / s / dist2(c, d) - 1 / fp(4)
        for w in [q, -q]:
            l, m = sub(c, d)
            yield ((c[0] + d[0]) / 2 - w * m, (c[1] + d[1]) / 2 + w * l)


def test(pts, D, o, R):
    p = pts + [D]
    c, d = pts[2:4]
    l, m = sub(o, c)
    U = R.gen()
    W = U * U + 1
    N = (U * m + l) * 2
    assert m != 0 and d[0] != c[0]
    param = [None] * 7
    param[2] = -l / m
    param[3] = (d[1] - c[1]) / (d[0] - c[0])
    assert param[2] != param[3]
    ex = [None if x is None else U - x for x in param]

    def md(x):  # squared distance to Y times W
        xx, yy = sub(c, x)
        return W * dist2(c, x) + N * (N + 2 * xx + U * (2 * yy))

    ds = [md(x) for x in p]

    def ar(i, j):
        x, y = p[i], p[j]
        dx, dy = sub(y, x)
        return W * det(sub(y, x), sub(c, x)) + N * (U * dx - dy)

    ars = {(i, j): ar(i, j) for i, j in choose(range(7), 2)}

    def dot(i, j):
        return ds[i] + ds[j] - W * dist2(p[i], p[j])  # twice dot at Y

    def rad(i, j):
        return ds[i] * ds[j] * dist2(p[i], p[j]), 4 * ars[i, j] ** 2

    def div(h, idx):
        for i in idx:
            if i in (2, 3):
                h, r = divmod(h, ex[i])
                assert r.is_zero()
        return h

    def endpoint(i, j, k):  # Y and i are endpoints. j,k completions
        x, y, z = p[i], p[j], p[k]
        aa, bb = direction(x, y, z)
        X, Y = (W * (c[0] - y[0]) + N, W * (c[1] - y[1]) + N * U)
        L, H = (W * (c[0] - z[0]) + N, W * (c[1] - z[1]) + N * U)
        return (X * H + Y * L) * aa - (X * L - Y * H) * bb

    def factors(S):
        # One factor and a homogeneous degree for each of the 39 comparisons.
        for i, j, h in choose(S, 3):
            for a, b, k in ((i, j, h), (i, h, j), (j, h, i)):
                x, y, z = p[a], p[b], p[k]
                g = dot(a, b) * det(sub(y, x), sub(z, x)) + ars[a, b] * (
                    dist2(x, z) + dist2(y, z) - dist2(x, y)
                )
                yield div(g, [a, b]), 2 - int(a in (2, 3)) - int(b in (2, 3))
                yield div(endpoint(k, a, b), [a, b, k]), 4 - len({2, 3} & {a, b, k})
        for i, j in choose(S, 2):
            k, l = sorted(set(S) - {i, j})
            a, b = rad(i, j)
            for w in (i, j):
                e, f = radius(p[w], p[k], p[l])
                yield div(a * f - b * e, [i, j] * 2), 4 - 2 * len({2, 3} & {i, j})
            if i == S[0]:
                e, f = rad(k, l)
                yield div(a * f - b * e, [i, j, k, l] * 2), 8 - 2 * len({2, 3} & set(S))

    h = R.zero()
    inf = True
    # Track vertical lines separately. One full-degree product makes U integral.
    tris = product((0, 4), (1, 5), (2, 3))
    for tri in tris:
        SS = sorted((*tri, 6))
        if has_repeat_four([p[i] for i in SS]):
            continue
        rowinf = False
        g = R.one()
        for r, q in factors(SS):
            assert r.degree() <= q
            if r.degree() < q:
                rowinf = True
            if r.is_zero():
                g = R.zero()
                break
            # Reducing intermediate products modulo h preserves the next gcd.
            if h.degree() >= 1:
                g = (g * r) % h
            else:
                g *= r
        h = h.gcd(g)
        inf &= rowinf
        if h.degree() == 0 and not inf:
            break
    return h, inf


def circle_checks(pool):
    cs = list(centers(sample()))
    assert len(set(tuple(map(int, o)) for o in cs)) == 4
    count = weighted = 0
    for d, vs in pool.items():
        for key, vals in vs:
            K = field_for(key)
            R = fq_default_poly_ctx(K)
            a = K.gen() if d > 1 else K(-key[0])
            z = tuple(R(coeffs)(a) for coeffs in vals)

            def embed(pt):
                return tuple(K(int(c)) for c in pt)

            pts = list(map(embed, sample()))
            for o in cs:
                h, inf = test(pts, z, embed(o), R)
                assert h.degree() == 0 and not inf
                count += 1
                weighted += d
    print("  circle tests (representatives, total)", count, weighted)
    print("  compatible discrete/circle pairs", 0)


def fifth_values():
    """Enumerate all reductions of the fifth signed parameter.
    In both one-vertex cases the quartic splits at these samples."""
    a, b, c, d = map(fp, FIFTH_INPUT)
    yield "product", -1 / (b * c * d)
    for name, i, j in [("common", a * a, b * b), ("private", b * b, a * a)]:
        k = d * d
        l = c * c
        score = (1 + i * j) * (1 + j * l) * (1 + l * i) / (i * j * l)
        f = nmod_poly(
            [1 + i * k, 0, (1 + i * k) * (i + k) - i * k * score, 0, (1 + i * k) * i * k], P
        )
        roots = sorted({int(x) for x, _ in f.roots()})
        assert f.degree() == len(roots) == 4
        for e in roots:
            assert f(fp(e)) == 0
            yield name, fp(e)


def check_one_pair(name, e):
    print("one pair", name, e, flush=True)
    a, b, c, d = map(fp, FIFTH_INPUT)
    pts = [(x, 1 / x) for x in (a, b, c, d, -a, e)]
    assert len({int(x * x) for x in (a, b, c, d, e)}) == 5
    for tri in choose(pts, 3):
        n, m = radius(*tri)
        assert n != 0 and m != 0
    # Only use quartets certified free of repeats after reduction.
    quartets = [set(q) for q in choose(range(6), 4) if not has_repeat_four([pts[i] for i in q])]
    print("  quartets", len(quartets))
    assert len(quartets) == (8 if name == "product" else 9)
    eq = equations(pts, quartets, one_pair=True, common_four=name == "product")
    assert all(len(s) < len(quartets) for _, s, _, _ in eq)
    co = surviving_covers(len(quartets), eq, pts, one_pair=True)
    by_factor = defaultdict(list)
    for ids, h in co.items():
        for f, _ in h.factor()[1]:
            by_factor[tuple(map(int, f.coeffs()))].append(ids)
    pool = verify(pts, eq, by_factor, one_pair=True)
    graph(pts, pool, one_pair=True)


if __name__ == "__main__":
    print("prime, projection, two-pair parameters", P, (A, B), PARAMS)
    pool = verify(sample(), *candidates())
    circle_checks(pool)
    graph(sample(), pool)
    print("one-pair parameters", FIFTH_INPUT)
    for name, e in fifth_values():
        check_one_pair(name, e)
    print("All checks passed.")
