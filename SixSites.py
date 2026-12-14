"""Exact local sharpness examples. Run with Python 3 and SymPy."""
from itertools import combinations
from sympy import Matrix, Poly, QQ, Rational, symbols

x = symbols("x")
F = Poly(3*x**6 - 39*x**5 - 170*x**4 + 575*x**3 + 370*x**2 - 828*x + 81, x, domain=QQ)
L, H = Rational(103340, 10**6), Rational(103341, 10**6)


def check(test, detail):
    if not test:
        raise ValueError(detail)


def reduced(y):
    return Poly(y, x, domain=QQ).rem(F)


def positive(y):
    """Sign proof on [L,H] by bounding each power individually."""
    p = reduced(y)
    lower = sum(a * (L if a >= 0 else H)**k for (k,), a in p.terms())
    check(lower > 0, ("lower bound", p, lower))


def vanishes(y):
    p = reduced(y)
    if p.is_zero:
        return True
    check(p.gcd(F).degree() == 0, ("undetermined", p))
    return False


def verify(name, gram, radius_sq, singles, expected):
    sites = range(6)
    pairs = list(combinations(sites, 2))
    distance = Matrix(6, 6, lambda i, j: gram[i, i]+gram[j, j]-2*gram[i, j])
    for i, j in pairs:
        positive(distance[i, j])
        positive(4*radius_sq-distance[i, j])
    triangles = set()
    for t in combinations(sites, 3):
        p, q, r = (distance[i, j] for i, j in combinations(t, 2))
        area16 = 4*p*q - (p+q-r)**2
        check(not vanishes(area16), ("collinear", t))
        if vanishes(p*q*r - radius_sq*area16):
            triangles.add("".join(map(str, t)))
    for u in combinations(sites, 4):
        check(not vanishes(distance.extract(u, u).det()), ("cyclic", u))
    check(triangles == set(expected.split()), triangles)
    unused = []
    for i, j in pairs:
        uses = sum(str(i) in t and str(j) in t for t in triangles)
        single = (i, j) in singles
        check(uses == 1 if single else uses <= 2, (i, j, uses))
        if not single:
            unused.extend([(i, j)] * (2-uses))
    print(name, "triangles", sorted(triangles), "remaining double-side slots", unused)


def cycle():
    check(F.eval(L) > 0 > F.eval(H), "root bracket")
    a = (22128*x**5 - 360672*x**4 - 223168*x**3 + 7095280*x**2
         - 13456912*x + 7188624)/2446848
    b = (-1308*x**5 + 30264*x**4 - 114832*x**3 - 702844*x**2
         + 1817604*x + 437724)/611712
    c = x
    g = Matrix([[2*a, 1-a, 1-c], [1-a, 2*b, 1-b], [1-c, 1-b, 2*c]])/2
    positive(a)
    positive(g[:2, :2].det())
    check(vanishes(g.det()), "rank")
    # Order P, -Q, R, -P, Q, -R.
    t = Matrix([[1, 0, 0], [0, -1, 0], [0, 0, 1],
                [-1, 0, 0], [0, 1, 0], [0, 0, -1]])
    singles = {(i, i+1) for i in range(5)} | {(0, 5)}
    verify("cycle", t*g*t.T, 3, singles, "013 024 025 034 124 135 145 235")


def two_triangles():
    t = Matrix([[0, 0], [-41, -3], [11, 23], [47, -79], [74, -58], [58, -56]])
    singles = set(combinations(range(3), 2)) | set(combinations(range(3, 6), 2))
    verify("two triangles", t*t.T, 65**2, singles, "013 023 124 134 235 245")


if __name__ == "__main__":
    cycle()
    two_triangles()
