"""Rigorous existence and exclusion checks. Run with python-flint 0.9.0."""
from itertools import combinations as C, product
from flint import arb, acb, arb_mat, ctx

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
ctx.prec = 512
V = range(8)
edges = list(C(V, 2))
blocks = [tuple(i for i in V if (n & i).bit_count() % 2 == k)
          for n in range(1, 8) for k in (0, 1)]
assert set(blocks) == {t for t in C(V, 4) if t[0]^t[1]^t[2]^t[3] == 0}
# Side indices, decimal Newton seeds, and two integer row relations.
examples = [
    ("35551540505050", """
        0.23828128426048142 -0.0026549000153279897
        0.12395790449635009 -2.7270813115163461
        -0.06702575580066622 -0.029334995557850456
        0.78925308816070783 -0.15489987281058479
        0.097525436973732546 -0.047926796919921889
        -1.773867473150039 0.44369441416301986
    """, [[0, -1, 0, 1, 0, 1, 0, 0, -1, 0, 1, 0, 1, 0], [0, 1, 0, -1, 0, -1, 0, 0, 0, -1, 0, 1, 0, 1]] ),
    ("02535520154005", """
        0.34003765862118429 0.099164799712865279
        0.88201383385576104 -1.2729523766890396
        0.68508232427585647 -0.04677257133059548
        0.44642563019321996 0.21869349732860272
        0.29821196689871421 0.072355844044622211
        0.78674442773940834 0.013500057712885188
    """, [[0, -1, 0, -1, 0, 1, -1, 0, 1, 0, 1, 0, 0, 0], [-1, 0, 1, 0, 0, 1, 0, 0, 0, -1, 0, -1, 1, 0]] ),
    ("20304040505050", """
        -1.7262600259755632 0.37409093675963723
        -0.99189410653338639 -2.3451706708169127
        0.16376726948599357 -1.8675866196312672
        -0.32245422692273173 -1.2571763005455165
        -0.68214097867236423 -1.083323045338707
        1.2213159042334631 0.52731192398108517
    """, [[0, 1, 0, -1, 0, -1, 0, 0, -1, 0, 1, 0, 1, 0], [0, -1, 0, 1, 0, 1, 0, 0, 0, -1, 0, 1, 0, 1]] ),
    ("02520530151005", """
        1.3601915594221548 0.073412152415300663
        0.044338305293559636 -0.4133550763773351
        1.1919106281948066 0.25712989993384705
        0.031676013549569476 0.33709332043608931
        -0.12860245271224915 0.38212752408677841
        -1.2509224495850679 -0.087505751459269879
    """, [[0, 1, 0, -1, 0, -1, -1, 0, -1, 0, 1, 0, 0, 0], [-1, 0, 1, 0, 0, 1, 0, 0, 0, -1, 0, -1, 1, 0]] ),
    ("02021535101055", """
        0.05940777251258092 -0.023901665681420506
        -0.072868141876811107 -0.090547288001532236
        1.0399922789514409 -1.2961332589735057
        0.080755263986812653 1.3819394429013632
        0.85821755657236409 -0.11629020461628602
        0.15716580593901811 0.071237265083887252
    """, [[0, 1, 0, -1, 0, -1, -1, 0, -1, 0, 1, 0, 0, 0], [1, 0, -1, 0, 0, -1, 0, 0, 0, -1, 0, 1, 1, 0]] ),
    ("10251045454045", """
        1.5981123790659912 -0.25833521551247812
        0.21790277254243096 -0.058960826413663951
        -1.0570583760455698 -0.95425200286680811
        -0.15462609706039215 0.20329971458177906
        0.14978295083371965 0.61364548549781339
        -0.22410604578354687 -0.64211540784209842
    """, [[1, 0, 0, 0, -1, 0, 0, 1, -1, 0, 0, 1, 1, 0], [0, 1, 0, -1, 0, -1, 0, 0, 0, -1, 0, -1, 0, 1]] ),
]


def equations(key, relations):
    rows, tests = [], []
    for block, digit in zip(blocks, key, strict=True):
        a, b = list(C(block, 2))[int(digit)]
        c, d = sorted(set(block) - {a, b})
        tests.append((a, b, c, d))
        rows.append([sum(int(set(e) == {a, j}) - int(set(e) == {b, j})
                         for j in (c, d)) for e in edges])
    omit = []
    for v in relations:
        j = max(i for i, n in enumerate(v) if n)
        assert v[j] == 1 and j not in omit
        assert all(sum(x*y for x, y in zip(v, col, strict=True)) == 0
                   for col in zip(*rows))
        omit.append(j)
    return tests, [t for i, t in enumerate(tests) if i not in omit]


def sites(x):
    return [acb(0), acb(1)] + [acb(*x[i:i+2]) for i in range(0, 12, 2)]


def system(x, basis):
    z = sites(x)
    f, jac = [], []
    for i, j, k, l in basis:
        a, b, c, d = (z[h] for h in (i, j, k, l))
        p, q = (a-c)*(a-d), (b-c)*(b-d)
        f.append((p*q.conjugate()).imag)
        for h in range(2, 8):
            for unit in (acb(1), acb(0, 1)):
                da, db, dc, dd = (unit if m == h else acb(0) for m in (i, j, k, l))
                dp = (da-dc)*(a-d) + (a-c)*(da-dd)
                dq = (db-dc)*(b-d) + (b-c)*(db-dd)
                jac.append((dp*q.conjugate() + p*dq.conjugate()).imag)
    return arb_mat(12, 1, f), arb_mat(12, 12, jac)


def certify(seed, basis):
    x = [arb(s).mid() for s in seed.split()]
    for _ in range(6):
        f, j = system(x, basis)
        x = [v.mid() for v in (arb_mat(12, 1, x) - j.inv()*f).entries()]
    f, j = system(x, basis)
    a = arb_mat(12, 12, [v.mid() for v in j.inv().entries()])
    assert 0 not in a.det()
    box = [v + arb(0, '1e-40') for v in x]
    _, jbox = system(box, basis)
    identity = arb_mat(12, 12, [int(i == j) for i in range(12) for j in range(12)])
    center = arb_mat(12, 1, x)
    image = center - a*f + (identity - a*jbox)*(arb_mat(12, 1, box) - center)
    assert all(v.contains_interior(w) for v, w in zip(box, image.entries()))
    return sites(box)


def norm(z):
    return z.real**2 + z.imag**2


def check(z, tests):
    lengths = [norm(z[a]-z[b]) for a, b in edges]
    assert all(d > 0 for d in lengths)
    assert all(0 not in d-e for d, e in C(lengths, 2))
    for a, b, c, d in C(z, 4):
        assert 0 not in ((a-c)*(b-d)*((a-d)*(b-c)).conjugate()).imag
    radii = {}
    for t in C(V, 3):
        a, b, c = (z[h] for h in t)
        area = ((a-c)*(b-c).conjugate()).imag
        assert 0 not in area
        radii[frozenset(t)] = norm((a-b)*(a-c)*(b-c))/(4*area**2)
    possible = {frozenset((s, t)) for s, t in C(radii, 2) if 0 in radii[s]-radii[t]}
    wanted = {frozenset((frozenset((a,b,c)), frozenset((a,b,d)))) for a,b,c,d in tests}
    assert possible == wanted and len(wanted) == 14
    supports = [s | t for s, t in wanted]
    assert all(sum(u <= set(f) for u in supports) == 1 for f in C(V, 5))
    for left in blocks[::2]:
        assert sum(len(u.intersection(left)) == 2 for u in supports) == 12
    return max(lengths)/min(lengths)


def row(i, j, k):
    c = (i-j)*(i-k)
    return [(v.conjugate()*c).imag for v in
            (acb(1), acb(0, 1), -j-k, -acb(0, 1)*(j+k), j*k)]


def minors(a, b):
    return {(i, j): a[i]*b[j]-a[j]*b[i] for i, j in C(range(5), 2)}


def compatible(p, q, common):
    def minor(i, j, k, l):
        return (p[i,j]*q[k,l] - p[i,k]*q[j,l] + p[i,l]*q[j,k]
                + p[k,l]*q[i,j] - p[j,l]*q[i,k] + p[j,k]*q[i,l])
    x = minor(0,1,3,4)
    y = -minor(0,1,2,4)
    t = minor(0,1,2,3)
    if common and 0 not in t:
        return False
    return (0 in minor(1,2,3,4)*t-x*x+y*y and
            0 in -minor(0,2,3,4)*t-2*x*y)


def options(z, side, other, tests):
    rows = {(i, u): row(z[i], z[j], z[k]) for i in side
            for u, (j, k) in enumerate(C(other, 2))}
    incidences = {}
    for i, u in rows:
        j, k = list(C(other, 2))[u]
        known = {i, j, k}
        for a, b, c, d in tests:
            if i in (a, b) and {j, k} == {c, d}:
                known.update((a, b))
        incidences[i, u] = known
    pairs = {}
    for r, s in C(rows, 2):
        if r[0] == s[0]:
            continue
        p = minors(rows[r], rows[s])
        if r[1] != s[1] or 0 in p[0,1]:
            pairs[r, s] = p, incidences[r] & incidences[s]
    triples = []
    for lines in C(side, 3):
        for choices in product(range(6), repeat=3):
            triple = list(C(zip(lines, choices), 2))
            if all(t in pairs for t in triple):
                triples.append(triple)
    return pairs, triples


def exclude(z, tests):
    for left in C(V, 4):
        if 0 not in left:
            continue
        right = sorted(set(V)-set(left))
        ps, ts = options(z, left, right, tests)
        qs, us = options(z, right, left, tests)
        cache = {}
        def allowed(p):
            if p not in cache:
                m, sites_p = ps[p]
                cache[p] = {q for q, (n, sites_q) in qs.items()
                            if compatible(m, n, sites_p & sites_q)}
            return cache[p]
        for a, b, c in ts:
            choices = allowed(a)
            if len(choices) >= 3:
                choices = choices & allowed(b) & allowed(c)
                assert not any(choices.issuperset(u) for u in us), (left, a, b, c)


if __name__ == '__main__':
    ratios = []
    for key, seed, relations in examples:
        tests, basis = equations(key, relations)
        z = certify(seed, basis)
        ratio = check(z, tests)
        print(key, ratio.str(10), flush=True)
        exclude(z, tests)
        ratios.append(ratio)
    assert all(0 not in d-e for d, e in C(ratios, 2))
