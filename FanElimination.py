"""Exact necessary conditions for the 15 forks. Run with python FanElimination.py."""

import sympy as sp
from FanModels import forks, cell
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
# Complex rational functions as numerator, denominator. Conjugation negates h.
from flint import fmpz_mpoly_ctx as ctx
from itertools import combinations

C = ctx.get(["p", "q", "h", "m"])
p, q, h, m = C.gens()
one = C.constant(1)


def bar(x):
    return x.compose(p, q, -h, m)


def add(x, y):
    a, b = x
    c, d = y
    return a * d + b * c, b * d


def sub(x, y):
    a, b = x
    c, d = y
    return a * d - b * c, b * d


def D(p):
    return (p - h) ** 2 - 1


I = bar(D(p)), D(p)
K = bar(D(q)), D(q)


def site(p, k, e):
    return add(((1 + e * h) * k[0], k[1]), ((1 - e * h) * (p + e + h), p + e - h))


x, y = site(p, K, 1), site(p, K, -1)
u, v = site(q, I, 1), site(q, I, -1)
a = one, one
i, j, k = add(a, K), add(I, K), add(I, a)
l = ((1 + h) * j[0], j[1])
L = (2 * (1 + h) * K[0], (1 + h * m) * K[1])


def fact(f):
    return [z for z, e in f.factor()[1]]


def norm(f):
    return f * bar(f)


def radius(t, z):
    # |t|² |z|² |t-z|² / (4 cross²)
    A = t[0] * z[1]
    B = z[0] * t[1]
    return (
        -norm(A) * norm(B) * norm(A - B),
        norm(t[1] * z[1]) * (A * bar(B) - B * bar(A)) ** 2,
    )


def colls(s):
    for a, b in combinations(range(4), 2):
        r, t = [s[j] for j in range(4) if j not in (a, b)]
        A, B = s[a], s[b]
        z = (
            sub(A, r)[0]
            * sub(A, t)[0]
            * B[1] ** 2
            * bar(sub(B, r)[0] * sub(B, t)[0] * A[1] ** 2)
        )
        yield z - bar(z)


T = 1 - h * h


def B(p, q):
    return T * norm(D(q)) + 4 * q * (p - q) * (T - 1) * (p * q + T), norm(D(q))


def classify():
    groups = {s: [] for s in "ABC"}
    for code in Path(__file__).with_name("FanCases.txt").read_text().split():
        for r, s, t, a, b, c, d in forks(code):
            (last,) = set(range(8)) - {r, s, t, a, b, c, d}
            R, S, U, V = [
                "".join(cell(code, z, w) for w in (a, b, c, d)) for z in (r, s, t, last)
            ]
            for flip in (False, True):
                b0, t0, c0 = R[0], R[2], S[2]
                assert len({b0, t0, c0, "3"}) == 4
                tr = str.maketrans(b0 + t0 + c0 + "3", "BTC?")
                assert [z.translate(tr) for z in (R, S, U)] == ["BBTT", "BBCC", "TTCC"]
                w = V.translate(tr)
                if set(w[:2]) == set("TC") and "B" in w[2:]:
                    tail = w[2:].replace("B", "", 1)
                    if tail in ("T", "B", "?"):
                        groups[{"T": "A", "B": "B", "?": "C"}[tail]].append(code)
                        break
                R, S, U, V = [z[2:] + z[:2] for z in (U, S, R, V)]
            else:
                raise ValueError(code)
    assert len(set(sum(groups.values(), []))) == 15
    for label, group in groups.items():
        assert len(group) == (3 if label == "A" else 6)
        print(label, *group)


# These factors cannot vanish: all sites differ from the apex.
excluded = fact(
    p
    * q
    * h
    * (p - q)
    * (p + q)
    * (p * q + T)
    * norm(D(p))
    * norm(D(q))
    * (1 - h * h * m * m)
)
for z in [i, j, k, x, y, u, v]:
    excluded.extend(fact(z[0]))


def reduced(poly):
    assert poly
    for z in fact(poly):
        if z in excluded:
            continue
        assert all(c % 2 == 0 for a, b, c, d in z.to_dict())
        # From here onwards the third slot represents H = h^2.
        yield C.from_dict(
            {(a, b, c // 2, d): n for (a, b, c, d), n in z.to_dict().items()}
        )


def residual(site, row, value):
    (f,) = reduced(sub(radius(site, row), value)[0])
    return f


def collisions(s):
    return list({str(z): z for w in colls(s) for z in reduced(w)}.values())


def core():
    b, c, t = B(p, q), B(q, p), (T, one)
    for row, values in [
        (i, [b, b, t, t]),
        (j, [b, b, c, c]),
        (k, [t, t, c, c]),
        (L, [t]),
        (l, [t, None, t]),
    ]:
        for site, value in zip([x, y, u, v], values):
            if value:
                assert not sub(radius(site, row), value)[0]
    return b, c


P, Q, H = sp.symbols("P Q H")


def sy(r):
    assert r.degrees()[3] == 0
    return sp.Poly.from_dict(
        {idx[:3]: int(n) for idx, n in r.to_dict().items()}, (P, Q, H)
    ).as_expr()


def gb(polys, *gens):
    return sp.groebner(polys, *gens, domain=sp.QQ)


def exceptional(f, g, rows, cols):
    for line in (P + 2, -P - 2, sp.Integer(-2)):

        def at(z):
            return sy(z).subs(Q, line)

        F, G = at(f), at(g)
        common = sp.gcd(F, G)
        expected = H - (1 if line == -2 else (P + 1) ** 2)
        assert sp.cancel(common / expected) in (1, -1)
        A, D = sp.cancel(F / common), sp.cancel(G / common)
        res = sp.resultant(A, D, H)
        assert res != 0
        skip = P * Q * (P - Q) * (P + Q)
        if line == -2:
            skip *= P - Q + 2  # q=p+2 already covered
        for w, _ in sp.factor_list(res)[1]:
            if sp.rem(skip.subs(Q, line), w, P) == 0 or not sp.Poly(w, P).count_roots():
                continue
            base = gb([A, D, w], H, P)
            assert base[0] == 1 or any(
                all(gb([*base, at(z)], H, P)[0] == 1 for z in family)
                for family in (rows, cols)
            )
        print("Excluded Q =", line)


def repeated_T(b, c, cols):
    rows = collisions([i, k, j, l])
    f = residual(y, l, c)
    other = residual(v, l, b)
    if f.compose(q, p, h, m) == -other:
        other = -other
    assert f.compose(q, p, h, m) == other
    div = (p - q) * (p * q + 1 - h)
    g = (f - other) // div
    assert g * div == f - other
    factors = fact(f.resultant(g, 2))
    (M,) = [
        z
        for z in factors
        if z
        not in fact(
            p
            * q
            * (p - q)
            * (p + q)
            * (p + 2)
            * (q + 2)
            * (p + q + 2)
            * (p - q + 2)
            * (p - q - 2)
        )
    ]
    assert M.compose(q, p, h, m) == M
    print("A: row, column factors", len(rows), len(cols), "main degrees", M.degrees())

    def project(z):
        return M.resultant(g.resultant(z, 2), 1)

    union = one
    for z in rows:
        w = project(z)
        union = (union // union.gcd(w)) * w
    assert union
    candidates = set()
    for z in cols:
        candidates.update(map(sy, fact(union.gcd(project(z)))))
    roots = [w for w in candidates if w != P and sp.Poly(w, P).count_roots()]
    print("Candidate univariate factors:", len(roots))
    assert len(roots) == 8
    exceptional_product = (P - Q) * (P + Q) * (P - Q - 2) * (P - Q + 2) * (P + Q + 2)
    for r in roots:
        for s in roots:
            basis = gb([r, s.subs(P, Q), sy(M)], Q, P)
            assert basis.reduce(exceptional_product.expand())[1] == 0
    exceptional(f, g, rows, cols)


def remaining(b, c, cols):
    # Project the two possible B hits separately. In the full case both apply.
    Y, U, V = residual(y, L, c), residual(u, L, b), residual(v, L, b)
    rows = collisions([i, k, j, L])
    assert all(w.degrees()[3] == 2 for w in (Y, U, V))
    # In the compressed ring h means H < 0. Remove only guaranteed units
    # at a valid point: differences of colors and norms of denominators.
    units = [p - q, p + q, p * q + 1 - h, h - 1]
    units.extend((z + e) ** 2 - h for z in [p, q] for e in [-1, 1])
    units.extend(reduced(sub(b, c)[0]))

    def project(w, z):
        res = w.resultant(z, 3)
        assert res
        return [r for r in fact(res) if r not in units]

    (F,) = project(Y, U)
    (G,) = project(Y, V)
    UV = project(U, V)
    assert len(UV) == 2
    print("B/C: YU, YV degrees in p,q,H:", F.degrees()[:3], G.degrees()[:3])
    print("B: UV alternatives:", [z.degrees()[:3] for z in UV])

    # Three quadratics with a common root have dependent coefficient rows.
    def coef(z, d):
        return C.from_dict(
            {(a, b, c, 0): n for (a, b, c, t), n in z.to_dict().items() if t == d}
        )

    def minor(w, z, r, s):
        return coef(w, r) * coef(z, s) - coef(w, s) * coef(z, r)

    det = (
        coef(Y, 0) * minor(U, V, 1, 2)
        - coef(Y, 1) * minor(U, V, 0, 2)
        + coef(Y, 2) * minor(U, V, 0, 1)
    )
    assert det
    # A row collision requires some row factor to vanish together with Y.
    row_proj = [Y.resultant(z, 3) for z in rows]
    assert all(row_proj)
    data = {
        "Y": [Y],
        "U": [U],
        "V": [V],
        "row": rows,
        "col": cols,
        "YU": [F],
        "YV": [G],
        "UV": UV,
        "det": [det],
        "Yrow": row_proj,
    }
    for label, z in [("YU", F), ("YV", G)]:
        zs = [z.resultant(w, 2) for w in cols]
        assert all(zs)
        data[label + "col"] = zs
        print(label, "column projections in p,q:", [w.degrees()[:2] for w in zs])
    if "--export" in sys.argv:
        import json

        # The FLINT name h is replaced with H after compression.
        Path("FanResidual.json").write_text(
            json.dumps(
                {
                    key: [str(z).replace("h", "H") for z in zs]
                    for key, zs in data.items()
                },
                indent=2,
            )
            + "\n"
        )


if __name__ == "__main__":
    classify()
    b, c = core()
    cols = collisions([x, y, u, v])
    repeated_T(b, c, cols)
    remaining(b, c, cols)
