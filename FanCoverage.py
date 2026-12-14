"""Exact exclusion of TCBB with five-set coverage. See FanCoverage.md.
Run python FanCoverage.py from the repository root, assertions enabled.
"""

from itertools import combinations
from flint import nmod_poly, fmpz_poly
from sympy import isprime
import FanElimination as E
from FanWitness import equations

p, q, H, m = E.C.gens()  # Third slot after compression is H = h^2.
one = E.one
O = (0 * one, one)


def factors(z):
    assert z
    return E.fact(z)


def remaining_factor(z, allowed):
    (result,) = [w for w in factors(z) if w not in allowed]
    return result


def project(Y, U, W):
    # Eliminate m, then H. Only factors nonzero in a valid grid are units.
    units = E.fact(
        q
        * (p - q)
        * (p * q + 1 - H)
        * (H - 1)
        * ((p - 1) ** 2 - H)
        * ((p + 1) ** 2 - H)
        * ((q - 1) ** 2 - H)
        * ((q + 1) ** 2 - H)
    )
    units.extend(E.reduced(E.sub(*E.core())[0]))  # B minus C
    A, F, G = [
        remaining_factor(a.resultant(b, 3), units) for a, b in [(W, U), (Y, U), (Y, W)]
    ]
    # For the dimension argument in FanCoverage.md, H must be algebraic
    # over p,q even on exceptional fibers. Its leading coefficient is constant.
    degree = A.degrees()[2]
    assert degree == 7
    assert [idx for idx in A.to_dict() if idx[2] == degree] == [(0, 0, degree, 0)]
    D = A.resultant(F, 2).gcd(A.resultant(G, 2))
    lines = factors(p * q * (p + q) * (p - q) * (p - q - 2) * (p - q + 2))
    M = remaining_factor(D, lines)
    assert M.degrees() == (17, 14, 0, 0)
    return A, F, G, M


def check_lines(A, F, cols):
    for sign in (-1, 1):
        Q = p + 2 * sign
        unit = (p + sign) ** 2 - H

        def clean(z):
            t = z.compose(p, Q, H, m)
            assert t
            while not t % unit:
                t = t // unit
            return t

        a = clean(A)
        r = a.resultant(clean(F), 2)
        skip = factors(p * Q * (p + Q))
        for col in cols:
            d = r.gcd(a.resultant(clean(col), 2))
            assert all(w in skip for w in factors(d))


def special_p(t, M, A, F, col):
    def at(z):
        return z.compose(one * t, q, H, m)

    d = at(M).gcd(at(A).resultant(at(col), 2)).gcd(at(F).resultant(at(col), 2))
    assert all(w in factors(q * (q - t) * (q + t)) for w in factors(d))


def specialize(f, vals, r):
    # Evaluate the prefix of variables, leaving one univariate polynomial.
    j = len(vals)
    assert all(k == 0 for k in f.degrees()[j + 1 :])
    a = [0] * (1 + f.degrees()[j])
    for idx, coeff in f.to_dict().items():
        v = int(coeff)
        for e, t in zip(idx, vals):
            v = v * pow(t, e, r) % r
        a[idx[j]] += v
    return nmod_poly([k % r for k in a], r)


def radius_lists(vals, r):
    # Compute directly in F_r[h]/(h^2-H). A pair (a,b) represents a+b*h.
    P, Q, S, t = vals

    def mul(a, b):
        return ((a[0] * b[0] + S * a[1] * b[1]) % r, (a[0] * b[1] + a[1] * b[0]) % r)

    def norm(a):
        return (a[0] ** 2 - S * a[1] ** 2) % r

    def diff(a, b):
        return ((a[0] - b[0]) % r, (a[1] - b[1]) % r)

    def ev(z):
        v = [0, 0]
        for (a, b, c, d), n in z.to_dict().items():
            v[c % 2] += int(n) * P**a * Q**b * S ** (c // 2) * t**d
        return tuple(w % r for w in v)

    def point(z):
        a, b = map(ev, z)
        inv = pow(norm(b), -1, r)
        return mul(a, (b[0] * inv, -b[1] * inv))

    def radius(x, y, z):
        a, b = diff(x, z), diff(y, z)
        den = -4 * S * (a[0] * b[1] - a[1] * b[0]) ** 2
        return norm(a) * norm(b) * norm(diff(a, b)) * pow(den, -1, r) % r

    for site in [E.u, E.v]:
        points = list(map(point, [O, E.i, E.j, E.L, site]))
        yield [radius(*tri) for tri in combinations(points, 3)]


def certify(d, prime, root, levels):
    # d irreducible over Q. A place over this chosen root suffices.
    assert isprime(prime) and not specialize(d, [], prime)(root)
    vals = [root]
    for polynomials in levels:
        zz = [specialize(f, vals, prime) for f in polynomials]
        # At least one relation must have a unit leading coefficient.
        assert any(
            w.degree() == f.degrees()[len(vals)] > 0 for w, f in zip(zz, polynomials)
        )
        z = zz[0]
        for w in zz[1:]:
            z = z.gcd(w)
        if z.degree() == 0:
            return "inconsistent"
        assert z.degree() == 1
        vals.append(int(-z[0] / z[1]))
    assert len(vals) == 4
    for radii in radius_lists(vals, prime):
        assert len(set(radii)) == 10
    return "both rainbow"


# The entries select primes and residue roots, never approximate coordinates.
# Per side, increasing p-degree. Each prime and root is verified above.
certificates = {
    "01": [(100003, 55222), (100003, 96795)],
    "02": [(100003, 80461), (100003, 26353)],
    "03": [(100003, 52066), (100003, 71964)],
    "12": [(100019, 89403), (100049, 89432)],
    "13": [(100003, 65284), (100003, 18506)],
    "23": [(100019, 9363), (100043, 81747)],
}


second = {
    "01": [(200003, 11201), (200003, 120239)],
    "02": [(200003, 125958), (200009, 198229)],
    "03": [(200009, 81141), (200003, 162060)],
    "12": [(200003, 182884), (200003, 136634)],
    "13": [(200003, 143030), (200003, 182293)],
    "23": [(200009, 191507), (200003, 191085)],
}


def univariate(z):
    assert z and z.degrees()[1:] == (0, 0, 0)
    a = [0] * (1 + z.degrees()[0])
    for idx, n in z.to_dict().items():
        a[idx[0]] = int(n)
    for w, _ in fmpz_poly(a).factor()[1]:
        yield E.C.from_dict({(k, 0, 0, 0): n for k, n in enumerate(w.coeffs()) if n})


def main():
    systems = dict(equations())
    assert set(systems) == set(certificates)
    Y, U, W = systems["01"][:3]
    V = E.residual(E.v, E.L, E.core()[0])
    A, F, G, M = project(Y, U, W)
    check_lines(A, F, [z[3] for z in systems.values()])
    print("Checked q = p ± 2 and main curve of bidegree (17,14)", flush=True)
    for side, (y, u, w, col) in systems.items():
        assert [y, u, w] == [Y, U, W]
        levels = [[A, F, G, col], [Y, U, W, V]]
        raw = factors(A.resultant(col, 2))
        # q = -p-2 occurs only for side 13. Check it on M separately.
        if p + q + 2 in raw:
            assert side == "13"
            raw.remove(p + q + 2)
            for d in univariate(M.compose(p, -p - 2, H, m)):
                if d in [p, p + 2]:
                    continue
                assert (
                    certify(d, 200003, 97943, [[M, p + q + 2]] + levels)
                    == "inconsistent"
                )
                assert (
                    certify(d, 100003, 61545, [[M, p + q + 2]] + levels)
                    == "inconsistent"
                )
        skip = factors(p * q * (p - q) * (p - q - 2) * (p - q + 2) * (p - 1))
        (N,) = [w for w in raw if w not in skip]
        special_p(1, M, A, F, col)
        large = []
        for d in univariate(M.resultant(N, 1)):
            if d == p:
                continue
            if d.degrees()[0] == 1:
                (t,) = [k for k in [-3, -2, 1, 2] if d == p - k]
                special_p(t, M, A, F, col)
            else:
                large.append(d)
        results = []
        for d, (prime, root) in zip(
            sorted(large, key=lambda z: z.degrees()[0]), certificates[side], strict=True
        ):
            results.append((d.degrees()[0], certify(d, prime, root, [[M, N]] + levels)))
        for d, (prime, root), (_, status) in zip(
            sorted(large, key=lambda z: z.degrees()[0]),
            second[side],
            results,
            strict=True,
        ):
            assert certify(d, prime, root, [[M, N]] + levels) == status
        print(side, results, flush=True)
    print("All six TCBB orders excluded under five-set coverage.")


if __name__ == "__main__":
    main()
