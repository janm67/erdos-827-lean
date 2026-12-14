"""One-hole five-set test. Run with assertions enabled. See FanHole.md."""

from pathlib import Path
from itertools import permutations
from math import comb, factorial
from time import monotonic
import sys

from flint import fmpz_poly, fmpz
from sympy import primerange, Poly
import FanElimination as E
from FanCoverage import certify, factors, remaining_factor, specialize, univariate
from FanWitness import equations

p, q, H, m = E.C.gens()
one = E.one
units = factors(
    p
    * q
    * (p - q)
    * (p + q)
    * (p * q + 1 - H)
    * (H - 1)
    * ((p - 1) ** 2 - H)
    * ((p + 1) ** 2 - H)
    * ((q - 1) ** 2 - H)
    * ((q + 1) ** 2 - H)
)
B, C = E.core()
(X,) = E.reduced(E.sub(B, C)[0])
units.append(X)
for value in (B, C):
    units.extend(E.reduced(E.sub(value, (one, one))[0]))


def setup():
    systems = dict(equations())
    Y, U, W = systems["01"][:3]
    V = E.residual(E.v, E.L, B)
    raw = list(E.colls([E.i, E.k, E.j, E.L]))
    # Sides ik,ij,kj fail geometrically. Side iL fills the hole.
    assert list(E.reduced(raw[2])) == [W]
    # On kL the repeated factor m-1 gives a point on the 0ij circle.
    terms = list(E.reduced(raw[4]))
    assert m - 1 in terms
    for r in terms:
        if r == m - 1:
            continue
        for S in (U, V):
            assert any(
                all(z in units for z in factors(r.resultant(t, 3))) for t in (Y, S)
            )
    (R,) = E.reduced(raw[5])  # side jL
    return Y, U, V, R, {side: v[3] for side, v in systems.items()}


def lines(A, F, G, cols, vertical):
    for Q in [p + 2, p - 2, -p + 2, -p - 2] + ([-2 * one] if vertical else []):

        def clean(z):
            t = z.compose(p, Q, H, m)
            assert t
            for x in units:
                y = x.compose(p, Q, H, m)
                assert y
                while True:
                    g = t.gcd(y)
                    if g.degrees() == (0, 0, 0, 0):
                        break
                    t = t // g
            return t

        a, f, g = map(clean, [A, F, G])
        R = a.resultant(f, 2).gcd(a.resultant(g, 2)).gcd(f.resultant(g, 2))
        for col in cols.values():
            c = clean(col)
            d = R
            for b in (a, f, g):
                d = d.gcd(b.resultant(c, 2))
            skip = p * Q * (p + Q) * (p - Q)
            if Q == -2 * one:
                skip *= p + 4  # q=p+2 already checked
            assert all(w in factors(skip) for w in factors(d))


def columns(A, cols, project):
    for side, Z in cols.items():
        skip = factors(
            p * q * (p - q) * (p - q - 2) * (p - q + 2) * (p + q + 2) * (p + q - 2)
        )
        N = remaining_factor(project(A, Z), skip)
        yield side, Z, N


def special(d, M, N):
    if d == p:
        return
    if d.degrees()[0] > 1:
        assert not Poly(E.sy(d), E.P).count_roots()
        return
    # Evaluate at the rational root, clearing powers of the denominator.
    num = -int(d.to_dict().get((0, 0, 0, 0), 0))
    den = int(d.to_dict()[(1, 0, 0, 0)])

    def at(z):
        k = z.degrees()[0]
        coefficients = {}
        for (a, b, _, _), v in z.to_dict().items():
            key = (0, b, 0, 0)
            coefficients[key] = coefficients.get(key, 0) + v * num**a * den ** (k - a)
        return E.C.from_dict(coefficients)

    forbidden = factors(
        at(
            q
            * (q - p)
            * (q + p)
            * (q - p - 2)
            * (q - p + 2)
            * (q + p - 2)
            * (q + p + 2)
        )
    )
    assert all(w in forbidden for w in factors(at(M).gcd(at(N))))


def check_extra(M, A, F, R, N):
    # Degree two in H. A,F,A+F each share a root with X on M.
    assert X.degrees()[2] == 2 and X.to_dict()[(0, 0, 2, 0)] == 1
    for z in (A, F, A + F):
        assert not z.resultant(X, 2) % M
    # A further common root with X != 0 forces the Sylvester determinant
    # to have zero first derivatives. Only one derivative is needed.
    D = R.derivative(0) % M
    for d in univariate(M.resultant(D, 1).gcd(M.resultant(N, 1))):
        special(d, M, N)


def modular(d, levels):
    for prime in primerange(100003, 101000):
        for root, _ in specialize(d, [], prime).roots():
            try:
                result = certify(d, prime, int(root), levels)
            except (AssertionError, ValueError, ZeroDivisionError):
                continue
            return result, prime, int(root)
    raise ArithmeticError(f"No certificate for degree {d.degrees()[0]}")


def verify_factors(poly, M, N, A, F, G, Z, Y, S, R):
    assert poly
    for w, _ in poly.factor()[1]:
        d = E.C.from_dict({(k, 0, 0, 0): n for k, n in enumerate(w.coeffs()) if n})
        if w.degree() <= 2:
            special(d, M, N)
        else:
            result = modular(d, [[M, N], [A, F, G, Z], [Y, S, R]])
            print("  degree", w.degree(), *result, flush=True)


def coefficients(z):
    a, b, *_ = z.degrees()
    data = [[0] * (a + 1) for _ in range(b + 1)]
    for (i, j, _, _), v in z.to_dict().items():
        data[j][i] = v
    return [fmpz_poly(row) for row in data]


def eliminate_q(M, N):
    # Exact Lagrange interpolation of the Sylvester determinant at consecutive
    # integers. Retain the q-degrees at every sample.
    f, g = map(coefficients, [M, N])
    a, b = len(f) - 1, len(g) - 1
    d = min(
        M.degrees()[0] * b + N.degrees()[0] * a,
        M.total_degree() * b + N.total_degree() * a - a * b,
    )
    start = 1
    while True:
        bad = next(
            (x for x in range(start, start + d + 1) if not f[-1](x) or not g[-1](x)),
            None,
        )
        if bad is None:
            break
        start = bad + 1

    def value(t):
        return fmpz_poly([x(t) for x in f]).resultant(fmpz_poly([x(t) for x in g]))

    def go(i, j):
        if i + 1 == j:
            return fmpz_poly([-start - i, 1]), fmpz_poly(
                [value(start + i) * comb(d, i) * (-1) ** (d - i)]
            )
        k = (i + j) // 2
        x, y = go(i, k)
        z, w = go(k, j)
        return x * z, y * z + w * x

    t = go(0, d + 1)[1]
    scale = fmpz(factorial(d))
    result = t // scale
    assert result * scale == t
    return result


def eliminate_H(f, g):
    def degree(z):
        return max(i + j + 2 * k for i, j, k, l in z.to_dict())

    a, b = f.degrees()[2], g.degrees()[2]
    d = min(
        f.degrees()[0] * b + g.degrees()[0] * a,
        degree(f) * b + degree(g) * a - 2 * a * b,
    )
    print("degree", d, flush=True)
    start = monotonic()
    # interpolate at consecutive integers
    first = 1
    data = []
    for i in range(d + 1):
        P = one * (first + i)
        x = f.compose(P, q, H, m)
        y = g.compose(P, q, H, m)
        assert (x.degrees()[2], y.degrees()[2]) == (a, b)
        data.append(x.resultant(y, 2))
        if i % 50 == 0:
            print(i, monotonic() - start, flush=True)

    def go(i, j):
        if i + 1 == j:
            return p - first - i, data[i] * (comb(d, i) * (-1) ** (d - i))
        k = (i + j) // 2
        x, y = go(i, k)
        z, w = go(k, j)
        return x * z, y * z + w * x

    t = go(0, d + 1)[1]
    s = t // factorial(d)
    assert s * factorial(d) == t
    print("done", monotonic() - start, flush=True)
    return s


def grid_codes():
    # Row and column permutations and transposition give exactly these codes.
    grid = ["BBTT", "BBCC", "TTCC", "TCB?"]
    inputs = set(Path(__file__).with_name("FanCases.txt").read_text().split())
    hits = set()
    for order in permutations("BCT"):
        codes = set()
        for a in permutations(range(4)):
            for b in permutations(range(4)):
                for transpose in [False, True]:
                    labels = [
                        grid[t][s] if transpose else grid[s][t] for s in a for t in b
                    ]
                    codes.add("".join(str((order + ("?",)).index(x)) for x in labels))
        (code,) = inputs & codes
        assert list(E.forks(code))
        hits.add(code)
        print("".join(order), code)
    assert len(hits) == 6


def run(name, project, finish):
    Y, U, V, R, cols = setup()
    S = {"U": U, "V": V}[name]
    A, F, G = [
        remaining_factor(a.resultant(b, 3), units) for a, b in [(R, S), (Y, S), (R, Y)]
    ]
    degree = F.degrees()[2]
    leading = E.C.from_dict(
        {k[:2] + (0, 0): n for k, n in F.to_dict().items() if k[2] == degree}
    )
    assert degree > 0 and all(w in units for w in factors(leading))
    print(name, "projecting H", flush=True)
    AF = project(A, F)
    AG = project(A, G)
    D = AF.gcd(AG)
    assert D
    skip = factors(
        p
        * q
        * (p + q)
        * (p - q)
        * (p - q - 2)
        * (p - q + 2)
        * (p + q - 2)
        * (p + q + 2)
        * (q + 2)
    )
    lines(A, F, G, cols, q + 2 in factors(D))
    small, M = sorted([w for w in factors(D) if w not in skip], key=len)
    print(name, "curve", M.degrees()[:2], flush=True)
    for side, Z, N in columns(A, cols, project):
        print(name, side, flush=True)
        check_extra(small, A, F, AF, N)
        verify_factors(finish(M, N), M, N, A, F, G, Z, Y, S, R)


if __name__ == "__main__":
    grid_codes()
    for name in sys.argv[1:] or ["U", "V"]:
        run(name, eliminate_H, eliminate_q)
        print(name, "excluded", flush=True)
