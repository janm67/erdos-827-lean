"""Exact specialization and orbit graphs for Matching.md (Python 3.10+).
Uses SevenExtension.py and TwoPairs.py with python-flint 0.9.0.
Run python3 Matching.py or pass a single case number 0 through 3.
"""

import sys
from collections import Counter, defaultdict
from functools import reduce
from itertools import combinations as choose, combinations_with_replacement
from math import gcd, lcm

from flint import fq_default_ctx, fq_default_poly_ctx
from SevenExtension import (
    P,
    A,
    B,
    T,
    V,
    fp,
    norm2,
    sub,
    det,
    dist2,
    radius,
    shared,
    surviving_covers,
    evaluate_t,
)
from TwoPairs import field_for, has_repeat, has_repeat_four

if not __debug__:
    raise RuntimeError("Run without -O")

PARAMS = (1427, 31513, 13711, 414)
assert (P, A, B) == (1000000009, 137, 173)


def add(p, q):
    return p[0] + q[0], p[1] + q[1]


def mul(p, s):
    return p[0] * s, p[1] * s


def rot(p):
    return -p[1], p[0]


def reflected(pts, i, j):
    """Center and squared radius for cell (i,j)."""
    u, v = [p for k, p in enumerate(pts) if k not in (i, j)]
    a, b = sub(u, pts[i]), sub(v, pts[i])
    o = mul(rot(sub(mul(b, norm2(a)), mul(a, norm2(b)))), -1 / (2 * det(a, b)))
    z = sub(add(u, v), add(o, pts[i]))
    assert dist2(z, u) == dist2(z, v) == norm2(o)
    return z, norm2(o)


def meet(o, r, q, s):
    d = sub(q, o)
    l = norm2(d)
    t = (l + r - s) / (2 * l)
    h = (r / l - t * t).sqrt()
    assert h != 0
    for b in (h, -h):
        x = add(o, add(mul(d, t), mul(rot(d), b)))
        assert dist2(x, o) == r and dist2(x, q) == s
        yield x


def bases():
    pts = [(fp(t), 1 / fp(t)) for t in PARAMS]
    for name, i, j in [("column", 2, 1), ("chain", 1, 2), ("disjoint", 2, 3)]:
        roots = list(meet(*reflected(pts, 0, 1), *reflected(pts, i, j)))
        if name != "disjoint":
            # The known common endpoint is an exact root before reduction.
            roots.remove(pts[3])
        for x in sorted(roots, key=lambda z: int(z[0])):
            assert x not in pts
            yield name, pts + [x]


def equiv(name, pts):
    """Use only the prescribed identities. Check there is no further equality."""
    blocks = {
        "column": [("023", "024", "034", "234")],
        "chain": [("013", "034"), ("023", "234")],
        "disjoint": [("012", "014"), ("023", "234")],
    }[name]
    eq = {t: (t,) for t in choose(range(5), 3)}
    for group in blocks:
        ts = tuple(tuple(map(int, t)) for t in group)
        for t in ts:
            eq[t] = ts
    values = {}
    for t in eq:
        a, b = radius(*(pts[i] for i in t))
        assert a != 0 and b != 0
        values[t] = a / b
    for i, j in choose(eq, 2):
        assert (values[i] == values[j]) == (eq[i] == eq[j])
    return eq


def tests(pts, qs, rs):
    Y = 5
    sites = pts + [(T, V)]
    out = {}
    for L, R in choose(choose(range(6), 3), 2):
        X = set(L + R)
        if Y not in X:
            continue
        X.remove(Y)
        masks = {k for k, q in enumerate(qs) if X <= q}
        if not masks:
            continue
        van = [0] * 5
        key = (L, R)
        # For a single moving triangle group all equal fixed radii.
        # If a completion is known on its side use the stronger signed test.
        if Y not in L or Y not in R:
            fixed, moving = (L, R) if Y in R else (R, L)
            key = ("P", rs[fixed], moving)
            onside = [t for t in rs[fixed] if set(moving[:-1]) <= set(t)]
            if len(onside) > 1:
                continue
            if onside:
                L, R = onside[0], moving
        common = set(L) & set(R)
        if len(common) == 2:
            rest = set(L) ^ set(R)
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
        for k in range(5):
            if k not in set(L + R):

                def rep(t):
                    return tuple(sorted(k if i == Y else i for i in t))

                if rs[rep(L)] == rs[rep(R)]:
                    van[k] = 1
        assert f.total_degree() == deg
        g = sum(
            c * (T - A * V) ** i * V**j * (1 - B * V) ** (deg - i - j)
            for (i, j), c in f.to_dict().items()
        )
        assert g.degrees()[1] == deg
        g = g * (fp(1) / g.coeffs()[0])
        if key in out:
            assert g == out[key][2]
            assert van + [inf] * 2 == out[key][3]
            out[key][1].update(masks)
        else:
            out[key] = ((L, R), masks, g, van + [inf] * 2)
    return list(out.values())


def factors(name, pts):
    rs = equiv(name, pts)
    qs = [set(q) for q in choose(range(5), 4) if not has_repeat_four([pts[i] for i in q])]
    eq = tests(pts, qs, rs)
    assert len(qs) == (4 if name == "column" else 3)
    assert all(len(s) < len(qs) for _, s, _, _ in eq)
    co = surviving_covers(len(qs), eq, pts)
    by_factor = defaultdict(list)
    for ids, h in co.items():
        for f, _ in h.factor()[1]:
            by_factor[tuple(map(int, f.coeffs()))].append(ids)
    print("  projected roots", sum(len(f) - 1 for f in by_factor))
    return eq, by_factor


def cross_points(pts):
    j = fp(-1).sqrt()
    for i, k in choose(range(5), 2):
        c, d = pts[i], pts[k]
        for h in (j, -j):
            yield mul(add(add(c, d), mul(rot(sub(c, d)), h)), 1 / fp(2)), {i, k}


def forced(w, pair):
    l, r = map(set, w)
    return 5 in l & r and len(l & pair) == len(r & pair) == 1 and pair <= l | r


def chain_exception(witnesses):
    # All sites over this projected root lie on the direction locus
    # for completions 1 and 4, and {0,1,3,Y} has a repeat.
    return ((0, 1, 5), (0, 4, 5)) in witnesses and any(
        set(l + r) <= {0, 1, 3, 5} for l, r in witnesses
    )


def validate(name, pts, eq, by_factor):
    special = Counter()
    crosses = list(cross_points(pts))
    pool = defaultdict(list)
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

        # Every cover allows at most one lift per image by transversality.
        assert all(transverse(ids) for ids in lists)
        weight = 1
        if not transverse(set.intersection(*map(set, lists))):
            cross = next((pr for w, pr in crosses if embed(w) == (x, y)), None)
            if cross is not None:
                assert deg == 1 and all(
                    transverse([i for i in ids if forced(eq[i][0], cross)]) for ids in lists
                )
                special["nonreal"] += 1
                continue
            if name == "column":
                # All these covers give the same known mate. Count it separately.
                assert deg == 1 and (-x, -y) == embed(pts[1])
                assert all(
                    transverse([i for i in ids if set(eq[i][0][0]) ^ set(eq[i][0][1]) == {1, 5}])
                    for ids in lists
                )
                special["mate"] += 1
                continue
            weight = len(lists)
            if weight > 2:
                assert name == "chain" and deg == 1
                assert all(chain_exception([eq[i][0] for i in ids]) for ids in lists)
                weight = 3
            special["weight " + str(weight)] += deg
        vals = [list(map(int, z.to_list())) for z in (x, y)]
        pool[deg].append((key, vals, weight))
    print("  special roots", dict(sorted(special.items())))
    assert special["mate"] == int(name == "column")
    return pool


def field_deg(d):
    return fq_default_ctx(P, d, fq_type="FQ_NMOD") if d > 1 else fq_default_ctx(P)


def orbit_table(pool):
    """Express a root of each factor in a single model for its degree."""
    table = {}
    for d, items in pool.items():
        K = field_deg(d)
        R = fq_default_poly_ctx(K)
        table[d] = (
            list(map(int, K.modulus().coeffs())),
            [list(map(int, R(list(key)).roots()[0][0].to_list())) for key, _, _ in items],
        )
    return table


def graph5(pts, pool):
    table = orbit_table(pool)
    size = sum(d * len(v) for d, v in pool.items())
    print("  candidates", size, flush=True)
    checked = edges = covered = 0
    adj = defaultdict(set)
    shifts = defaultdict(set)
    for a, b in combinations_with_replacement(sorted(pool), 2):
        m, n = lcm(a, b), gcd(a, b)
        field = field_deg(m)
        ring = fq_default_poly_ctx(field)
        base = [(field(int(x)), field(int(y))) for x, y in pts]
        triples = list(choose(range(5), 3))

        def val(ab):
            x, y = ab
            return x / y if y != 0 else None

        radii = [val(radius(*(base[i] for i in t))) for t in triples]

        def prepare(x):
            fixed = {(i, j): val(radius(base[i], base[j], x)) for i, j in choose(range(5), 2)}
            masks = 0
            values = []
            for idx, tri in enumerate(triples):
                f, g, h = [fixed[t] for t in choose(tri, 2)]
                s = (radii[idx], f, g, h)
                if None not in s and all(u != v for u, v in choose(s, 2)):
                    masks |= 1 << idx
                values.append((f, g, h))
            return x, masks, values, [dist2(x, w) for w in base]

        def embeddings(d, count):
            out = []
            mod, roots = table[d]
            gen = ring(mod).roots()[0][0]
            for (key, vals, _), root_coeff in zip(pool[d], roots, strict=True):
                f = ring(list(key))
                root = ring(root_coeff)(gen)
                orbit = [root.frobenius(i) for i in range(d)]
                assert all(f(w) == 0 for w in orbit)
                assert all(u != v for u, v in choose(orbit, 2))
                out.append([prepare(tuple(ring(cs)(w) for cs in vals)) for w in orbit[:count]])
            return out

        def possible(X, Y):
            # Reject quickly only when one five-set has ten distinct
            # squared radii with nonzero denominators. Otherwise do every test.
            x, mask, fx, dx = X
            y, other, fy, dy = Y
            mask &= other
            if not mask:
                return True
            idx = (mask & -mask).bit_length() - 1
            base3 = triples[idx]
            h, k, l = fx[idx]
            r, s, t = fy[idx]
            if h in (r, s, t) or k in (r, s, t) or l in (r, s, t):
                return True
            L = dist2(x, y)
            g = sub(y, x)
            prev = [radii[idx], h, k, l, r, s, t]
            for i in base3:
                e = det(g, sub(base[i], x))
                if e == 0:
                    return True
                w = L * dx[i] * dy[i] / (4 * e * e)
                if w in prev:
                    return True
                prev.append(w)
            return False

        left = embeddings(a, n if a == b else 1)
        right = left if a == b else embeddings(b, n)
        for i, ys in enumerate(left):
            for j, zs in enumerate(right):
                if a == b and j < i:
                    continue
                same = (a, i) == (b, j)
                for h in range(n):
                    if same and h == 0:
                        continue
                    u, v = ys[0], zs[h]
                    assert u[0] != v[0]
                    checked += 1
                    covered += m if same else 2 * m
                    if possible(u, v) and all(
                        has_repeat((*tri, u[0], v[0])) for tri in choose(base, 3)
                    ):
                        edges += m if same else 2 * m
                        if same:
                            shifts[a, i].add(h)
                        adj[a, i].add((b, j))
                        adj[b, j].add((a, i))
    assert covered == size * (size - 1) and edges % 2 == 0
    print("  unordered pairs, shifts tested", covered // 2, checked)
    print("  passing pairs", edges // 2, flush=True)
    return adj, shifts


def certificate(pool, adj, shifts):
    def weight(x):
        d, i = x
        return pool[d][i][-1] * (1 + len(shifts[x]))

    vertices = {(d, i) for d in pool for i in range(len(pool[d]))}

    def bound(S):
        return max([weight(x) + bound({y for y in S & adj[x] if y > x}) for x in S] + [0])

    cap = bound(vertices)
    print("  weighted clique bound", cap)

    # Fix one occupied root. Every other occupied root in this orbit
    # must occur at a different passing relative shift.
    def code(x):
        d, i = x
        assert i < 10000
        return d * 10000 + i

    E = sorted((code(x), code(y)) for x in vertices for y in adj[x] if x < y)
    W = sorted((code(x), weight(x)) for x in vertices if weight(x) > 1)
    print(
        "  internal shifts", [(code(x), sorted(shifts[x])) for x in sorted(vertices) if shifts[x]]
    )
    print("  weights", W)
    print("  edges", E)
    return cap


def check(index, name, pts):
    print("Case", index, name, "fifth site", tuple(map(int, pts[4])), flush=True)
    pool = validate(name, pts, *factors(name, pts))
    cap = certificate(pool, *graph5(pts, pool))
    assert cap <= [3, 4, 2, 2][index]
    print("  site bound", 5 + int(name == "column") + cap, flush=True)


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["0"], ["1"], ["2"], ["3"]):
        raise SystemExit("usage: python3 Matching.py [0|1|2|3]")
    for index, (name, pts) in enumerate(bases()):
        if not sys.argv[1:] or sys.argv[1:] == [str(index)]:
            check(index, name, pts)
