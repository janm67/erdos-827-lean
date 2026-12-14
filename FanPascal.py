"""Exact elimination for two six-cycle grids. See FanPascal.md."""

from itertools import combinations, product
from pathlib import Path
import csv
import sympy as sp

if not __debug__:
    raise RuntimeError("Enable assertions")

from flint import fmpz_mpoly_ctx

R = fmpz_mpoly_ctx.get(["k", "h", "t", "u"])
k, h, t, u = R.gens()
one = R.constant(1)
O = R.constant(0)
a, b, c = k * t * t, k, h * (1 - t) ** 2
L = (u + 1, u + t, u)


def dot(P, Q):
    return sum(x * y for x, y in zip(P, Q))


def F(P, m):
    x, y, z = P
    s = sum(P)
    return (
        a * y * z
        + b * x * z
        + c * x * y
        - s * (a * b * z + a * c * y + b * c * x)
        + a * b * c * s * s
        + m * dot(P, L) ** 2
    )


def cross(P, Q):
    return tuple(P[i] * Q[j] - P[j] * Q[i] for i, j in [(1, 2), (2, 0), (0, 1)])


def lin(P, Q, p=1, q=1):
    return tuple(p * x + q * y for x, y in zip(P, Q))


def red(P):
    x, y, z = P
    g = x.gcd(y).gcd(z)
    return tuple(i // g for i in P)


def meet(P, Q):
    return red(cross(P, Q))


def sec(P, Q, m):
    f = F(Q, m)
    return red(lin(P, Q, f, f - F(lin(P, Q), m)))


I = [(one, O, O), (O, one, O), (O, O, one)]
J = [lin(p, (one, one, one), 1, -v) for p, v in zip(I, (a, b, c))]

# Column 3 joins second intersections on rows 0 and 2.
D = meet(
    sec(meet(I[0], J[0]), meet(I[0], J[1]), k),
    sec(meet(I[2], J[2]), meet(I[2], J[0]), h),
)
raw = F(meet(I[1], D), h)
divisor = (k - h) * (F(I[0], h) // h)
U = raw // divisor
assert U * divisor == raw and U.degrees() == (4, 2, 12, 6)


# Substitute the pole of the Euclidean line at infinity.
def H(P, Q):
    return F(lin(P, Q), 0) - F(P, 0) - F(Q, 0)


M = [tuple(H(x, y) for x in I) for y in I]
Z = red(cross(lin(M[0], M[2], u, -u - 1), lin(M[1], M[2], u, -u - t)))


def G(P, Q):
    return H(P, Q) * dot(Z, L) - dot(P, L) * H(Z, Q)


def W(P, Q):
    return dot(Z, cross(P, Q))


def collision(lines, a, b, j, k):
    p, q, r, s = [meet(lines[m], lines[n]) for m in (a, b) for n in (j, k)]
    return G(p, r) * W(q, s) + W(p, r) * G(q, s)


def choices(i, j):
    a, b, c, d = i, j, i + 3, j + 3
    return [
        (a, b, c, d),
        (c, d, a, b),
        (a, c, b, d),
        (a, d, b, c),
        (b, c, a, d),
        (b, d, a, c),
    ]


def strip(z, fs):
    assert z
    for f in fs:
        while not z % f:
            z = z // f
    return z


def coefficients(z, n):
    return [
        R.from_dict(
            {
                tuple(w if l != n else 0 for l, w in enumerate(a)): v
                for a, v in z.to_dict().items()
                if a[n] == r
            }
        )
        for r in range(z.degrees()[n] + 1)
    ]


def project(w):
    g = strip(collision(I + J, *w), [h, k, t, t - 1, k - h])
    return strip(
        U.resultant(g, 1),
        [k, dot(L, meet(I[0], J[1])), F(I[1], h) // h, t, t - 1, t + u, u],
    )


T, X = sp.symbols("t u")


def polynomial(z):
    assert all(not (i or j) for i, j, r, s in z.to_dict())
    return sp.Poly.from_dict(
        {(r, s): int(v) for (i, j, r, s), v in z.to_dict().items()}, T, X
    ).as_expr()


def basis(fs):
    return sp.groebner([polynomial(z) for z in fs], T, X, order="grevlex", domain=sp.QQ)


def check_h():
    # If all three coefficients vanish then their pairwise k-resultants vanish.
    cs = coefficients(U, 1)
    p = t * t * u + t * t + t + u
    factors = [u, u + 1, t, t - 1, t + u, p]
    fs = [strip(x.resultant(y, 0), factors) for x, y in combinations(cs, 2)]
    assert basis(fs).reduce(X**2)[1] == 0

    # Remaining branch p=0. Clear the denominator in u=-(t^2+t)/(t^2+1).
    def branch(z):
        d = z.degrees()[3]
        f = sum(
            v * (-t * t - t) ** i * (t * t + 1) ** (d - i)
            for i, v in enumerate(coefficients(z, 3))
        )
        return strip(f, [k * (1 + t * t) - 1, t, t - 1])

    v, w = map(branch, cs[:2])
    f = strip(v.resultant(w, 0), [t, t - 1, t + 1, t * t + 1, 3 * t * t + 2 * t + 1])
    assert f.total_degree() == 0


def check_k(z):
    cs = coefficients(z, 0)[::-1]
    fs = [strip(q, [t, t - 1, t + u, u, u + 1, t * t + 1]) for q in cs[:6] if q]
    assert list(basis(fs)) == [1]


def check_codes():
    from FanAngles import canonical, options

    with Path(__file__).with_name("FanApex.csv").open() as f:
        codes = [
            r["grid"]
            for r in csv.DictReader(f)
            if "3" not in r["grid"] and r["designs"] == "1"
        ]
    for code, rows, last in [
        ("0011010212212002", [0, 1, 3, 2], "2211"),
        ("0011010220022121", [0, 1, 2, 3], "2121"),
    ]:
        assert sum(canonical(s) == code for s in codes) == 6
        cols = [2, 1, 0, 3]
        assert (
            "".join(code[i * 4 + j] for i in rows for j in cols)
            == "100101020022" + last
        )
        blocks = [set(g[0]) for g in list(options(code))[:12]]
        for i, j in combinations(range(3), 2):
            assert {rows[i], rows[j], 4 + cols[i], 4 + cols[j]} in blocks


def run():
    check_codes()
    check_h()
    families = []
    for i, j in combinations(range(3), 2):
        sample = []
        for w in choices(i, j):
            z = project(w)
            if (i, j) == (0, 1):
                check_k(z)
            v = z.subs({"t": 3, "u": 7})
            assert v.degrees()[0] == z.degrees()[0]
            sample.append(v)
        families.append(sample)
        print((i, j), [q.degrees()[0] for q in sample], flush=True)
    for f, g in combinations(families, 2):
        for v, w in product(f, g):
            assert v.gcd(w).total_degree() == 0
    print("All 108 pairwise projection resultants are nonzero polynomials.")


def final_row(word):
    # Both patterns end in B. T0 is the second B on column D.
    T0 = sec(meet(D, I[0]), meet(D, I[2]), k)
    assert word in ("2211", "2121")
    rows = []
    for line, letter in zip(J, word[:3], strict=True):
        m = k if letter == "1" else h
        P = cross(cross(T0, I[0]), line)
        Q = cross(cross(T0, I[1]), line)
        f, g = F(P, m), F(Q, m)
        rows.append(red((f, F(lin(P, Q), m) - f - g, g)))
    return rows


def save(directory):
    import json

    path = Path(directory)
    path.mkdir(exist_ok=True, parents=True)
    data = {"U": str(U), "pole": list(map(str, Z)), "column": list(map(str, D))}
    for word in ("2211", "2121"):
        rows = final_row(word)
        det = dot(rows[0], cross(rows[1], rows[2]))
        assert det
        print(word, "determinant", len(det), "terms, degrees", det.degrees())
        data[word] = [list(map(str, r)) for r in rows]
    for i, j in combinations(range(3), 2):
        data[f"block_{i}{j}"] = [
            {
                "side": w[:2],
                "equation": str(collision(I + J, *w)),
                "projection": str(project(w)),
            }
            for w in choices(i, j)
        ]
    (path / "pascal.json").write_text(json.dumps(data, indent=2) + "\n")


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser()
    parser.add_argument("--export", metavar="DIR")
    args = parser.parse_args()
    run()
    if args.export:
        save(args.export)
