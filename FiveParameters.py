"""Exact checks for FiveParameters.md. Run python3 -I FiveParameters.py."""
from collections import Counter
from itertools import combinations
from sympy import Matrix, Poly, Rational, symbols, prod


def dist2(a, b):
    return (a[0]-b[0])**2 + (a[1]-b[1])**2


def area(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])


def gp(points):
    return (len(set(points)) == len(points)
            and all(area(*t) != 0 for t in combinations(points, 3))
            and all(Matrix([[1, x, y, x*x+y*y] for x, y in t]).det() != 0
                    for t in combinations(points, 4)))


def radius_fraction(t):
    return prod(dist2(a, b) for a, b in combinations(t, 2)), 4*area(*t)**2


def radii(points):
    return [Rational(*radius_fraction(t)) for t in combinations(points, 3)]


def no_rainbow(points):
    return all(len(set(radii(t))) < 10 for t in combinations(points, 5))


def direction(x, p, q):
    a, b = x[0]-p[0], x[1]-p[1]
    c, d = x[0]-q[0], x[1]-q[1]
    return a*c-b*d, a*d+b*c


def shared(x, y, p, q):
    a, b = direction(x, p, q)
    c, d = direction(y, p, q)
    return a*d-b*c


def extension_factors(B, Y):
    """Polynomial factors for B plus Y. A zero factor means B had a repeat.
    B is a quartet of rational points in general position.
    """
    assert len(B) == 4 and gp(B)
    if len(set(radii(B))) < 4:
        return [('automatic', Poly(0, *Y))]
    sites = (*B, Y)
    tris = list(combinations(range(5), 3))
    pairs = []
    for t, u in combinations(tris, 2):
        if 4 not in t and 4 not in u:
            continue
        side = sorted(set(t) & set(u))
        if len(side) == 2:
            p, q = sorted(set(t) ^ set(u))
            x, y = side
            f = shared(sites[x], sites[y], sites[p], sites[q])
            kind = 'endpoint' if 4 in side else 'completion'
        else:
            assert len(side) == 1
            a, b = radius_fraction(tuple(sites[i] for i in t))
            c, d = radius_fraction(tuple(sites[i] for i in u))
            f = a*d - b*c
            kind = 'two moving triangles' if 4 in side else 'one moving triangle'
        pairs.append((kind, Poly(f, *Y)))
    return pairs


def check_family():
    # The first two points stay fixed. All derivatives use the three
    # incidence equations, with no central symmetry imposed.
    pt = ((1, 0), (-1, 0), (1, 2), (-1, -2), (3, 1), (-3, -1))
    assert gp(pt) and no_rainbow(pt)
    coords = symbols('x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5')
    z = tuple(zip(coords[::2], coords[1::2]))
    values = dict(zip(coords, sum(pt, ())))
    cycle = ((0, 2), (2, 4), (4, 0))
    eq = Matrix([shared(z[i], z[i+1], z[j], z[j+1]) for i, j in cycle])
    assert eq.subs(values) == Matrix.zeros(3, 1)
    for five in combinations(range(6), 5):
        assert any({i, i+1, j, j+1} <= set(five) for i, j in cycle)
    minor = eq.jacobian([coords[i] for i in (4, 5, 8)]).subs(values)
    assert minor == Matrix([[8, 8, 0], [40, 30, -40], [0, 0, 22]])
    assert minor.det() == -1760
    print('Six-site family in general position. Jacobian minor', minor.det())
    return pt


def check_factors(pt):
    Y = symbols('u v')
    B = tuple((j, j*j) for j in (0, 1, 2, 4))
    factors = extension_factors(B, Y)
    bounds = {'completion': 2, 'endpoint': 2, 'one moving triangle': 4,
              'two moving triangles': 6}
    counts = Counter(k for k, f in factors)
    assert counts == {'completion': 12, 'endpoint': 12, 'one moving triangle': 12,
                      'two moving triangles': 3}
    assert all(0 < f.total_degree() <= bounds[k] for k, f in factors)
    budget = sum(bounds[k] for k, f in factors)
    assert budget == 114 and budget**2 == 12996
    print('Rainbow quartet.', dict(counts), 'Degree budget', budget)
    assert extension_factors(pt[:4], Y)[0][1].is_zero
    # Test every possible sixth site in the example and all its deletions.
    # Also check an unrelated rational quartet over a grid, including negatives.
    hits = Counter()

    def compare(quartet, point, tests):
        q = (*quartet, point)
        if gp(q):
            actual = len(set(radii(q))) < 10
            match = any(f.eval(dict(zip(Y, point))) == 0 for _, f in tests)
            assert match == actual
            hits[actual] += 1

    for quartet in combinations(pt, 4):
        tests = extension_factors(quartet, Y)
        for point in pt:
            if point not in quartet:
                compare(quartet, point, tests)
    for x in range(-4, 6):
        for y in range(-4, 6):
            compare(B, (x, y), factors)
    assert hits[True] >= 30 and hits[False] > 0
    print('General-position tests.', hits[True], 'repeats and', hits[False], 'rainbows')


if __name__ == '__main__':
    check_factors(check_family())
