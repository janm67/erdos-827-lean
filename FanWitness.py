"""Rigorous local TCBB witnesses. Requires python-flint and FanElimination."""

from itertools import combinations, permutations
from flint import arb, acb, arb_mat, ctx
import FanElimination as E

# Entries are side indices among x,y,u,v and approximate p,q,d,m with h=id.
seeds = {
    "TCB": (
        "01",
        "6.037472522580411 -3.1654958985153177 0.752772664181264 -0.7111565621607301",
    ),
    "CBT": (
        "13",
        "1.2455985259233846 -0.5645312050054797 0.9092031153516633 2.9901880498150524",
    ),
    "BTC": (
        "01",
        "-0.5077672038821727 -13.524287455666412 2.2476889496260144 -0.4449406255790966",
    ),
    "BCT": (
        "01",
        "0.5845577565003307 -1.3548231984687682 0.17134576040323163 -1.7516401222061566",
    ),
}


def equations():
    b, c = E.core()
    p, q, h, T = E.p, E.q, E.h, E.T
    F = p * q * (p * p - p * q + q * q - 2 * h * h - 2) + T * T
    assert E.sub(b, c)[0] == 4 * (T - 1) * (p * p - q * q) * (p * q + T) * F
    Y = E.residual(E.y, E.L, c)
    U = E.residual(E.u, E.L, b)
    origin = (0 * E.one, E.one)
    (W,) = E.reduced(next(E.colls([origin, E.L, E.u, E.v])))
    # The same factor gives the row collision on side i,L.
    assert W in list(E.reduced(list(E.colls([E.i, E.k, E.j, E.L]))[2]))
    for (a, b), poly in zip(combinations(range(4), 2), E.colls([E.x, E.y, E.u, E.v])):
        (col,) = E.reduced(poly)
        yield str(a) + str(b), [Y, U, W, col]


def evaluate(polys, point):
    powers = [[arb(1)] for _ in point]
    for j, v in enumerate(point):
        for _ in range(max(z.degrees()[j] for z in polys)):
            powers[j].append(powers[j][-1] * v)

    def value(poly):
        total = arb(0)
        for indices, coef in poly.to_dict().items():
            term = arb(coef)
            for k, r in enumerate(indices):
                term *= powers[k][r]
            total += term
        return total

    return [value(poly) for poly in polys]


def certify(F, seed):
    J = [z.derivative(k) for z in F for k in range(4)]

    def jac(point):
        return arb_mat(4, 4, evaluate(J, point))

    def vec(point):
        return arb_mat(4, 1, point)

    t = list(map(arb, seed.split()))
    t[2] = -t[2] * t[2]
    for _ in range(5):
        t = [v.mid() for v in (vec(t) - jac(t).inv() * vec(evaluate(F, t))).entries()]
    # Take a fixed dyadic preconditioner. Enclose the fixed-point map
    # z -> z - A F(z) on the box by the mean value theorem.
    A = arb_mat(4, 4, [z.mid() for z in jac(t).inv().entries()])
    assert 0 not in A.det()
    box = [z + arb(0, "1e-40") for z in t]
    identity = arb_mat(4, 4, [int(a == b) for a in range(4) for b in range(4)])
    result = (
        vec(t)
        - A * vec(evaluate(F, t))
        + (identity - A * jac(box)) * (vec(box) - vec(t))
    )
    assert all(z.contains_interior(w) for z, w in zip(box, result.entries()))
    return box


def general(sites):
    for a, b, c in combinations(sites, 3):
        assert 0 not in ((a - c) * (b - c).conjugate()).imag
    for a, b, c, d in combinations(sites, 4):
        assert 0 not in ((a - c) * (b - d) * ((a - d) * (b - c)).conjugate()).imag


def radius(a, b):
    return (abs(a * b * (a - b)) / (2 * (a * b.conjugate()).imag)) ** 2


def extend(sites, R):
    # Give each marked site two completions at each squared radius.
    marks = [acb(2, 3) / 17, acb(-3, 4) / 19]
    points = sites + marks
    spokes = {}
    for index, w in enumerate(marks, 9):
        for label, r in R.items():
            for sign in (-1, 1):
                center = w * (1 + acb(0, sign * (4 * r / abs(w) ** 2 - 1).sqrt())) / 2
                z = acb(13, len(points))
                spokes[index, len(points)] = label
                points.append(center * (1 + z / z.conjugate()))
    for n in range(1, 15):
        points.append(acb(n + 5, n**2 + 3 * n + 7))
    assert len(points) == 37
    general(points)
    for a, b in combinations(range(1, 37), 2):
        if b < 9:
            continue
        observed = radius(points[a], points[b])
        for label, r in R.items():
            assert (0 in observed - r) == (spokes.get((a, b)) == label)
    # Each extension still fails the global counterexample property already
    # within its nine-site core. Exhibit five sites with ten distinct radii.
    for subset in [(0, 1, 2, 4, 7), (0, 1, 2, 4, 8)]:
        radii = [
            radius(points[a] - points[c], points[b] - points[c])
            for a, b, c in combinations(subset, 3)
        ]
        assert all(0 not in r - s for r, s in combinations(radii, 2))


def geometry(box, order):
    p, q, H, m = box
    assert H < 0
    h = acb(0, (-H).sqrt())

    def unit(z):
        return (z + h) / (z - h)

    I, K = [unit(r + 1) * unit(r - 1) for r in (p, q)]
    i, j, k = 1 + K, I + K, 1 + I
    L = 2 * (1 + h) * K / (1 + h * m)

    def site(r, Z, e):
        return (1 + e * h) * Z + (1 - e * h) * unit(r + e)

    x, y = site(p, K, 1), site(p, K, -1)
    u, v = site(q, I, 1), site(q, I, -1)
    rows, cols = [i, j, k, L], [x, y, u, v]
    sites = [acb(0)] + rows + cols
    general(sites)
    R = {"B": radius(i, x), "C": radius(j, u), "T": 1 - H}
    a, b, c = [R[r] for r in order]
    assert 0 < a and a < b and b < c
    for group in (rows, cols):
        for a, b in combinations(group, 2):
            for r in R.values():
                assert 0 not in radius(a, b) - r
    # Secondary consistency check only. Exact incidences come from the identities and F.
    for a, labels in zip(rows, ["BBTT", "BBCC", "TTCC", "TCBB"]):
        for b, label in zip(cols, labels):
            assert 0 in radius(a, b) - R[label]
    extend(sites, R)
    return [v.str(10) for v in R.values()]


def code(order):
    grid = ["BBTT", "BBCC", "TTCC", "TCBB"]
    candidates = set()
    for r in permutations(range(4)):
        for c in permutations(range(4)):
            a, b = r, c
            candidates.add("".join(str(order.index(grid[s][t])) for s in a for t in b))
            candidates.add("".join(str(order.index(grid[t][s])) for s in a for t in b))
    valid = candidates & set(
        E.Path(__file__).with_name("FanCases.txt").read_text().split()
    )
    (result,) = valid
    assert list(E.forks(result))
    return result


if __name__ == "__main__":
    ctx.prec = 384
    systems = dict(equations())
    assert len(set(code("".join(s)) for s in permutations("BCT"))) == 6
    for order, (side, t) in seeds.items():
        box = certify(systems[side], t)
        print(order, code(order), geometry(box, order), flush=True)
