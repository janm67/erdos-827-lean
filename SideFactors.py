"""Exact audits for the two polynomial encodings and the four-site growth rule.

Coordinates are rational pairs. Radii, including the input to grow(), are squared.
Tested with Python 3 and SymPy 1.14. Run directly for the regression examples.
"""
from collections import Counter
from itertools import combinations
from math import prod
from sympy import I, Poly, QQ, QQ_I, Rational, simplify, sqrt, symbols

s = symbols("s")


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def dist(p, q):
    return sum((x-y)**2 for x, y in zip(p, q))


def tables(points):
    """Side -> {third label: squared radius}. Check general position en route."""
    points = [tuple(map(Rational, p)) for p in points]
    n = len(points)
    require(n >= 3 and len(set(points)) == n, "need distinct sites")
    rows = {e: {} for e in combinations(range(n), 2)}
    for (i, j), row in rows.items():
        a, b = points[i], points[j]
        seen = set()
        for k, c in enumerate(points):
            if k in (i, j):
                continue
            u, v = a[0]-c[0], a[1]-c[1]
            w, x = b[0]-c[0], b[1]-c[1]
            det = u*x-v*w
            require(det != 0, ("collinear", i, j, k))
            cot = (u*w+v*x)/det
            require(cot not in seen, ("concyclic through", i, j, k))
            seen.add(cot)
            row[k] = dist(a, b)*(1+cot**2)/4
    return rows


def polynomial(roots):
    return Poly(prod(s-r for r in roots), s, domain=QQ_I)


def spoke_gcd(rows, p):
    """GCD of the side products and their derivatives on the star of p."""
    result = Poly(0, s, domain=QQ)
    for edge, row in rows.items():
        if p in edge:
            f = Poly(prod(s-r for r in row.values()), s, domain=QQ)
            result = result.gcd(f).gcd(f.diff())
            if result.is_one:
                break
    return result.monic().set_domain(QQ_I)


def mod_test(f, g):
    """Certify coprimality via a degree-preserving reduction i -> 256 mod 65537."""
    prime = 65537

    def reduce(poly):
        out = []
        for coeff in poly.all_coeffs():
            a, b = coeff.as_real_imag()
            out.append((int(a.p)*pow(int(a.q), -1, prime) +
                        256 * int(b.p)*pow(int(b.q), -1, prime)) % prime)
        return Poly.from_list(out, s, modulus=prime)

    try:
        u, v = reduce(f), reduce(g)
    except ValueError:
        return False
    return (u.degree() == f.degree() and v.degree() == g.degree()
            and u.gcd(v).degree() == 0)


def residual_gcd(points, p):
    """Independently match the monic square in the center coordinate."""
    zero = Poly(0, s, domain=QQ_I)
    one = Poly(1, s, domain=QQ_I)
    # Descending powers in the center variable z, coefficients in QQ(i)[s].
    coeff = [one]
    x, y = map(Rational, points[p])
    for j, (u, v) in enumerate(points):
        if j == p:
            continue
        w = (Rational(u)-x) + I*(Rational(v)-y)
        form = [one, Poly(-w, s, domain=QQ_I), Poly(s*w/w.conjugate(), s, domain=QQ_I)]
        new = [zero]*(len(coeff)+2)
        for i, a in enumerate(coeff):
            for k, b in enumerate(form):
                new[i+k] += a*b
        coeff = new
    n = len(points)-1
    half = [one]
    result = zero
    for k in range(1, 2*n+1):
        err = coeff[k] - sum((half[i]*half[k-i] for i in
                             range(max(1, k-n), min(n, k-1)+1)), zero)
        if k <= n:
            half.append(err.mul_ground(Rational(1, 2)))
        else:
            if result.is_zero:
                result = err
            elif not err.is_zero:
                if mod_test(result, err):
                    return one
                # A nonzero constant last subresultant proves coprimality.
                result = result.subresultants(err)[-1]
                if result.degree() == 0:
                    return one
    require(not result.is_zero, "zero residual family")
    return result.monic()


def audit(points, p, rows=None):
    rows = tables(points) if rows is None else rows
    full = spoke_gcd(rows, p)
    delta = residual_gcd(points, p)
    peak = max(dist(tuple(map(Rational, points[p])), tuple(map(Rational, x)))
               for x in points)/4
    extra = delta.exquo(full**2)
    require(extra in (polynomial([]), polynomial([peak])), ("unexpected factor", extra))
    return full.as_expr().factor(), delta.as_expr().factor()


def profile(rows, radii):
    """Return missing pairs, single pairs per root, and all common full sites."""
    radii = tuple(radii)
    counts = {e: Counter(row.values()) for e, row in rows.items()}
    missing = {r: [e for e, t in counts.items() if not t[r]] for r in radii}
    singles = {r: [e for e, t in counts.items() if t[r] == 1] for r in radii}
    doubled = [e for e, t in counts.items() if all(t[r] == 2 for r in radii)]
    sites = set().union(*rows)
    full = [p for p in sorted(sites) if all(e in doubled for e in rows if p in e)]
    return missing, singles, doubled, full


def grow(rows, radii, seed):
    """A certificate records two distinct old pairs and their labels at each step."""
    known, steps = set(seed), []
    for _ in range(len(set().union(*rows)) - len(known)):
        hits = {}
        for edge in combinations(sorted(known), 2):
            for c, r in rows[edge].items():
                if c not in known and r in radii:
                    hits.setdefault(c, []).append((edge, r))
        choices = [c for c in hits if len(hits[c]) >= 2]
        if not choices:
            break
        c = min(choices)
        steps.append((c, *hits[c][:2]))
        known.add(c)
    return known, steps


def seeds(rows, radii, a):
    """Enumerate successful two-face seeds anchored at a."""
    for e, row in rows.items():
        if a not in e:
            continue
        for c, d in combinations([i for i in row if row[i] in radii], 2):
            seed = (*e, c, d)
            known, steps = grow(rows, radii, seed)
            if len(known) == len(row)+2:
                yield seed, steps


def centers(p, q, radius_sq):
    """Candidate centers through two known distinct sites."""
    dx, dy = q[0]-p[0], q[1]-p[1]
    h = radius_sq/dist(p, q) - Rational(1, 4)
    if h < 0:
        return []
    x, y = (p[0]+q[0])/2, (p[1]+q[1])/2
    return [(x-dy*t, y+dx*t) for t in (sqrt(h), -sqrt(h))]


def replay(points, seed, steps):
    """Check a certificate against rational data, reconstructing each new site.

    Only the seed is read initially. A step uses previously recovered sites
    and the two pair/radius labels. The supplied point selects a branch.
    """
    def read(i):
        return tuple(map(Rational, points[i]))

    known = {i: read(i) for i in seed}
    branches = []
    for k, ((a, b), r), ((c, d), u) in steps:
        require(k not in known and {a, b} != {c, d}, "invalid step")
        candidates = set()
        for o in centers(known[a], known[b], r):
            for v in centers(known[c], known[d], u):
                f = simplify(dist(o, v))
                if f == 0:
                    continue  # concentric or four concyclic sites
                t = simplify((r-u+f)/(2*f))
                h = simplify(r/f-t*t)
                if h < 0:
                    continue
                dx, dy = v[0]-o[0], v[1]-o[1]
                for w in (sqrt(h), -sqrt(h)):
                    candidates.add((simplify(o[0]+dx*t-dy*w), simplify(o[1]+dy*t+dx*w)))
        candidates.difference_update(known.values())
        require(0 < len(candidates) <= 8 and read(k) in candidates, ("branch", k))
        known[k] = next(p for p in candidates if p == read(k))
        branches.append(len(candidates))
    require(len(known) == len(points), "stalled")
    return branches


def tests():
    # Three unit centers at (1,0), (0,1), (-3/5,-4/5) and their pair sums.
    u = [(0, 0), (1, 1), ('-3/5', '1/5'), ('2/5', '-4/5')]
    for p in range(4):
        require(audit(u, p) == (s-1, (s-1)**2), ("ordinary full radius", p))
    # Add a lone tangent diameter at the same radius.
    v = u + [('10/13', '24/13')]
    require(audit(v, 0) == (1, s-1), "tangent")
    print("Ordinary full root has order two. Tangent-only false positive has order one.")
    w = [(0, 0), (-41, -3), (11, 23), (47, -79), (74, -58), (58, -56)]
    rows = tables(w)
    r = 65**2
    missing, singles, doubled, full = profile(rows, [r])
    require((len(missing[r]), len(singles[r]), len(doubled), full) == (3, 6, 6, []), "profile")
    for p in range(6):
        audit(w, p, rows)
    seed, steps = next(seeds(rows, [r], 0))
    require(len(steps) == 2, "growth")
    print("Six-site test", seed, steps, "candidates", replay(w, seed, steps))
    # On a positive parabola no four points lie on one circle.
    sites = [(i, i*i) for i in range(1, 38)]
    require(audit(sites, 0) == (1, 1), "degree-72 test")
    print("37-site negative control passed.")


if __name__ == "__main__":
    tests()
