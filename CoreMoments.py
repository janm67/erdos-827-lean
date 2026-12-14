"""Exact circumcenter certificates. Python 3 standard library for verification.
Optional --search uses SciPy for discovery and SymPy to recover rational weights.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from pathlib import Path
import json
import sys

GROUPS = 'abe'
PAIRS = [''.join(p) for p in combinations_with_replacement(GROUPS, 2)]
TYPES = [''.join(t) for t in combinations_with_replacement(GROUPS, 3)
         if t != ('e', 'e', 'e')]
CASES = {(32, 10): [750, 825, 1000],
         (32, 11): [750, 825, 940, 980, 995, 1000],
         (31, 8): [750, 910, 1000]}
FILE = Path(__file__).with_suffix('.json')


class Form(dict):
    """Sparse homogeneous linear form, with the key 'one' for constants."""
    def __add__(self, other):
        if other == 0:
            return self
        out = Form(self)
        for k, v in other.items():
            out[k] = out.get(k, 0) + v
            if out[k] == 0:
                del out[k]
        return out

    __radd__ = __add__

    def __rmul__(self, c):
        return Form({k: F(c)*v for k, v in self.items() if c*v})

    def __sub__(self, other):
        return self + (-1)*other


def var(key):
    return Form({key: F(1)})


def multiplicity(t, pair):
    i, j = pair
    k = t.count(i)
    return k*(k-1)//2 if i == j else k*t.count(j)


def rows(n, a, lo, hi):
    """Each entry is (is_equality, form). All forms must be <= 0."""
    sizes = dict(a=a, b=n-a, e=37-n)
    upper = F(hi, 1000)
    cap = dict(a=upper, b=upper, e=6-5*F(lo, 1000))
    one = var('one')
    R = {}

    def add(name, form, eq=False):
        if name in R:
            raise ValueError(name)
        R[name] = (eq, form)

    def gram(i, j):
        return var('g' + ''.join(sorted((i, j))))

    for i in GROUPS:
        add('disk.'+i, var(i)-sizes[i]*cap[i]*one)
        add('sum.'+i, gram(i, i)-sizes[i]*var(i))

    for v in product(range(-3, 4), repeat=3):
        if max(map(abs, v)) == 3 and v > (0, 0, 0):
            add('psd.'+','.join(map(str, v)), sum(
                (-x*y)*gram(i, j) for i, x in zip(GROUPS, v)
                for j, y in zip(GROUPS, v)))

    for pair in PAIRS:
        i, j = pair
        h, k = sizes[i], sizes[j]
        ts = [t for t in TYPES if multiplicity(t, pair)]
        num = sum(multiplicity(t, pair)*var(t) for t in ts)
        sq = sum(var(t+pair) for t in ts)
        centers = sum(multiplicity(t, pair)*var(t+'o') for t in ts)
        if i == j:
            count = h*(h-1)*one
            dist = 2*(h*var(i)-gram(i, i))
            moment = F(3, 4)*count+gram(i, i)-var(i)
        else:
            count = 2*h*k*one
            dist = 2*(h*var(j)+k*var(i)-2*gram(i, j))
            moment = F(3, 4)*count+2*gram(i, j)
        full = pair != 'ee'
        add('count.'+pair, num-count, full)
        add('dist.'+pair, sq-dist, full)
        if full:
            add('center.'+pair, centers-moment, True)
            for x, y in sorted({(i, j), (j, i)}):
                lhs = sum((t.count(y)-int(x == y))*var(t+x) for t in ts)
                add('ends.'+x+y, lhs-2*(sizes[y]-int(x == y))*var(x), True)

    for t in TYPES:
        N, O = var(t), var(t+'o')
        for i in sorted(set(t)):
            add('radius.'+t+i, var(t+i)-t.count(i)*cap[i]*N)
        for pair in PAIRS:
            m = multiplicity(t, pair)
            if not m:
                continue
            d = F(1, m)*var(t+pair)
            u = sum(F(1, t.count(i))*var(t+i) for i in pair)
            add('chord.'+t+pair, d-3*N)
            add('length.'+t+pair, d-2*u)
            # Young's inequality applied to 2 o dot (p+q-2o).
            for p in map(F, ['1/10', '1/4', '1/2', '1', '2', '4', '8']):
                for sign in (-1, 1):
                    add('polar.'+t+pair+'.'+str(p*sign),
                        sign*(u-2*O-F(3, 2)*N)-p*O-(1/p)*(3*N-d))
        if t in ('aaa', 'bbb'):
            add('acute.'+t, O-(upper-F(3, 4))*N)
            add('sides.'+t, 6*N-var(t+t[:2]))
        if t in ('aab', 'abb'):
            long = 'aa' if t == 'aab' else 'bb'
            add('obtuse.'+t, var(t+'ab')-var(t+long))
        if t == 'abe':
            add('opposite', var(t+'ab')-var(t+'ae')-var(t+'be'))

    for key in sorted(set().union(*(set(f) for eq, f in R.values()))):
        if key != 'one' and not key.startswith('g'):
            add('positive.'+key, (-1)*var(key))
    return R


def solve(R):
    import numpy as np
    from scipy.optimize import linprog
    from sympy import Matrix, linsolve
    keys = ['one'] + sorted(set().union(*(set(v) for _, v in R.values()))-{'one'})
    mat = [[v.get(k, 0) for _, v in R.values()] for k in keys]
    target = [1]+[0]*(len(keys)-1)
    result = linprog([int(not eq) for eq, f in R.values()],
                     A_eq=np.array(mat, dtype=float), b_eq=target,
                     bounds=[(None if eq else 0, None) for eq, f in R.values()])
    if not result.success:
        raise ValueError(result.message)
    support = np.flatnonzero(abs(result.x) > 1e-8)
    M = Matrix([[row[i] for i in support] for row in mat])
    vec, = linsolve((M, Matrix(target)))
    return {list(R)[i]: str(x) for i, x in zip(support, vec) if x}


def verify(R, weights):
    total = Form()
    for name, value in weights.items():
        eq, f = R[name]
        w = F(value)
        if not eq and w < 0:
            raise ValueError('negative multiplier on '+name)
        total = total+w*f
    if total != var('one'):
        raise ValueError(total)


def main(search):
    certs = {} if search else json.loads(FILE.read_text())
    for (n, a), points in CASES.items():
        if points[0] != 750 or points[-1] != 1000 or points != sorted(set(points)):
            raise ValueError('interval coverage')
        for lo, hi in zip(points, points[1:]):
            key = f'{n}-{a}-{lo}-{hi}'
            R = rows(n, a, lo, hi)
            if search:
                certs[key] = solve(R)
            verify(R, certs[key])
            print(key, len(certs[key]), 'rows verified, residual 1 <= 0', flush=True)
    if search:
        FILE.write_text(json.dumps(certs, indent=2, sort_keys=True)+'\n')


if __name__ == '__main__':
    main('--search' in sys.argv)
