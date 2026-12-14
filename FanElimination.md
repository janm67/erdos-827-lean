# Eliminating coordinates in the 15 overlapping grids

The local conditions in [FanPolynomial.md](FanPolynomial.md) exclude three of the 15 ordered overlap grids by exact symbolic computation. A [follow-up computation](FanWitness.md) realizes four of the six TCBB grids locally. [Five-set coverage](FanCoverage.md) excludes all six TCBB orders from a counterexample. Six one-hole grids remain undecided. The count concerns the list in FanCases.txt only. The argument requires both internal four-site collisions and general position (distinct sites, no three collinear, no four concyclic).

| Fourth row, up to the symmetries below | Count | Result |
|---|---:|---|
| A, T C B T | 3 | Excluded |
| B, T C B B | 6 | Two simultaneous projected equations plus compatibility tests |
| C, T C B ? | 6 | Either of two projected equations plus compatibility tests |

The excluded row-major codes are `0011001212201221`, `0011002212022211` and `0011010222002211`.

## Reproduction and verification boundary

Build the dependencies as in FanPolynomial.md. Run from the repository root with Lean 4.33.1 and Python 3.12.

```sh
LEAN_PATH="$PWD" lean FanReduction.lean
python -m pip install python-flint==0.9.0 sympy==1.14.0 z3-solver
python FanElimination.py --export
```

FanReduction.lean verifies the alternate-center sum, perpendicularity, gap identity and strict radius inequality under explicit hypotheses. The complex parametrization below is a written argument. FanElimination.py independently checks the radius identities, enumerates the codes, and runs exact integer polynomial and rational Gröbner basis computations. It uses FanModels for indexing only. The elimination is outside Lean. Omit --export to skip writing FanResidual.json.

## Coordinates

Transpose if needed, permute within the two column pairs and, if needed, exchange the two pairs together with i,k and B,C. The first three rows in column order x,y,u,v are

| | x | y | u | v |
|---|---|---|---|---|
| i | B | B | T | T |
| j | B | B | C | C |
| k | T | T | C | C |

Letters denote distinct squared radii. Forgetting their order gives necessary conditions for each ordered code. Choose x as the T hit of the fourth row. The eventual signs fix the order u,v, so allow both placements of the last two entries.

Put the apex at 0 in the complex plane. By the orthocentric identities the centers of the faces 0jk, 0ik, 0ij are respectively
$I=(j+k-i)/2$, $J=(i+k-j)/2$, $K=(i+j-k)/2$.
They have the same nonzero norm. Divide coordinates by J and rescale squared radii accordingly. Now

$$J=1,\quad |I|=|K|=1,\quad i=1+K,\quad j=I+K,\quad k=1+I.$$

The rectangle identities give $x+y=i+j$ and $u+v=k+j$. Let A and A' be the centers for 0kx and 0ky. They are distinct by general position and sum to k, as they are the two centers on the perpendicular bisector at the given radius. The alternate centers $x-A,y-A'$ have squared norm T and sum to $2K$. Their deviations from K are perpendicular to K. Thus they are $(1+h)K,(1-h)K$ for a purely imaginary h, where $T=1-h^2$. The face radius is off the palette, hence $T>1$. The same argument for u,v gives $(1+h)I,(1-h)I$ after ordering this pair.

Write $A=(1-h)Z$, $A'=(1+h)W$ with Z,W unit. Since $A+A'=1+I$ is nonzero, dividing this sum by its conjugate gives $ZW=I$. Consequently
$(Z-1)(W-1)=h(W-Z)$. Neither Z nor W is 1, since then both would be 1 and $i=j$. The real numbers $h(Z+1)/(Z-1)$ and $h(W+1)/(W-1)$ differ by 2. Call them $p+1,p-1$. Use q for the second pair. With $D(t)=(t-h)^2-1$ we get

$$I=\overline{D(p)}/D(p),\qquad K=\overline{D(q)}/D(q).$$

For $e=1,-1$ respectively, x,y equal
$(1+eh)K+(1-eh)(p+e+h)/(p+e-h)$.
Interchange p,q and K,I for u,v. Substituting into the squared radius formula yields

$$B=T+\frac{4q(p-q)(T-1)(pq+T)}{|D(q)|^2},\qquad C=B(q,p).$$

Here B on the right of the second identity means the first formula with arguments exchanged. The script checks all twelve cells by cross multiplication. The factors $p,q,p-q,pq+T$ are nonzero by color distinctness, as is $p+q$ since $p=-q$ would imply $B=C$. Denominators $t\pm1\pm h$ never vanish for real t. Site numerators are nonzero by distinctness from the apex.

The fourth site L and k give distinct centers for chord 0x at T. Thus L lies on the circle with center $(1+h)K$ through 0. Every nonzero point on it has the form

$$L=2(1+h)K/(1+hm),\quad m\in\mathbb R,$$

since the real part of the center divided by L is 1/2.

## A. Two T hits

The second T hit gives another center $(1\pm h)I$ on chord 0L. The two centers sum to L. The minus choice forces $L/j=1+h(K-I)/(K+I)$ real, violating noncollinearity. Thus $L=(1+h)j$, and the second T hit is u.

Use $H=h^2<0$. The remaining y and v equations after removing nonzero factors are $f(p,q,H)=0$ and $f(q,p,H)=0$ up to sign. Set

$$g=\frac{f(p,q,H)-f(q,p,H)}{(p-q)(pq+1-H)}.$$

For a collision on side AB with completions R,S the ratio
$(A-R)(A-S)/((B-R)(B-S))$ is real. Indeed equal circumradii give equal absolute sines of the two directed angles. Equal angles modulo π would make the four sites concyclic, so their sum is zero modulo π. Clearing denominators and taking the difference with the conjugate gives the test used in the script. Over all six sides, some factor from each block must vanish. There are four distinct remaining row factors and six column factors.

1. The H-resultant of f,g leaves a symmetric factor M of bidegree (10,10) and possible exceptional lines $p=-2,q=-2,p-q=\pm2,p+q=-2$ after removing known nonzero factors.
2. On M, for any required vanishing factor r, $\operatorname{Res}_q(M,\operatorname{Res}_H(g,r))$ must vanish. Take the lcm over row choices and intersect with each column projection by gcd. After exact real-root counting and removal of p, eight univariate factors remain. Swapping p,q exchanges i,k and the column pairs, preserving the system, so the same list applies to q.
3. For each of the 64 pairs the script reduces $(p-q)(p+q)(p-q-2)(p-q+2)(p+q+2)$ to zero modulo the two factors and M. Hence every surviving possibility lies on an exceptional line.
4. By symmetry test $q=p+2,-p-2,-2$ in that order. The common factor of f,g after substitution is up to sign $H-(p+1)^2$ for the first two and $H-1$ for the last. These cannot vanish. Eliminate H after division. For every remaining real-root factor of the resultant, the equations are inconsistent or one entire collision family is impossible by unit ideal tests. The last line skips the already tested intersection with $q=p+2$.

## B and C. One T hit

Y,U,V denote the equations for y at C and u,v at B, respectively. All are quadratic in m. Eliminating m from Y,U and Y,V gives one necessary factor each, of respective degrees (12,14,9) and (16,18,13) in p,q,H. Factors removed here are nonzero by the preceding arguments, including the factor of B minus C.

* B needs both factors, one of the two UV factors, and the zero determinant of the three coefficient rows.
* C needs YU if u carries B, or YV if v carries B. The missing cell must eventually avoid all three colors.
* Both need one row and one column collision. The export includes the original reduced equations, seven row factors, six column factors, and the corresponding Yrow resultants in m and YUcol and YVcol resultants in H. Array indices preserve the associated collision choice. Polynomial strings use ^ for exponentiation.

Projections can introduce spurious roots. A next test is to fix a column factor and use both bivariate projections for B, then lift candidates to common H and m and check the row factors, radius ordering, general position and forbidden cells. No existence conclusion follows from the projections alone.
