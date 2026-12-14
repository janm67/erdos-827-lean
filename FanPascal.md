# A one-dimensional bound for two six-cycle patterns

For either pattern below, under the general position, stopped palette and 12-mixed-pair assumptions of [FanApex](FanApex.md), the family of realizations **up to similarity has real dimension at most one**. More precisely, two parameters t,u lie on an explicit finite union of proper plane algebraic curves. For each fixed t,u there are at most 520 possibilities per pattern up to similarity, including reflections. The family could be empty. This calculation does not establish a realization or an exclusion.

These are the two patterns with the fewest extended choices in [FanAngles.csv](FanAngles.csv), accounting for 12 of the 108 full codes with one matching bijection. Rename 0,1,2 as A,B,C. Reverse the first three columns and, for the first pattern only, exchange the last two rows.

| Row | Column 0 | Column 1 | Column 2 | Column 3 |
|---|---|---|---|---|
| 0 | B | A | A | B |
| 1 | A | B | A | C |
| 2 | A | A | C | C |
| 3 in `0011010212212002` | C | C | B | B |
| 3 in `0011010220022121` | C | B | C | B |

The dimension bound uses the first three rows, three forced Steiner supports and the B at the last corner. It does not enumerate millions of shared-side choices.

## The circumcenter plane

Draw the eight perpendicular bisectors between the apex and the outer sites. The row and column lines intersect at the triangle centers. A, B and C denote three concentric circles of centers about the apex. No two lines are parallel by noncollinearity, and no three are concurrent by nonconcyclicity. Intersections within either block avoid all three circles by the stopped palette condition.

In the leading three-by-three square, the six off-diagonal centers lie on A. In cyclic graph order the hexagon sides are row 0, column 1, row 2, column 0, row 1, column 2. Pascal's theorem puts the three diagonal centers on one line. Equivalently, on A the products of the three row equations and of the three column equations have the same six simple zeros, so some linear combination is A times a line. That line contains all three diagonal centers.

Use this line as the line at infinity of an auxiliary affine chart. Take homogeneous coordinates x,y,z with $S=x+y+z$, and the first three rows $I_i$ the coordinate lines $x_i=0$. This normalization is possible because the diagonal line avoids the three row vertices by nonconcurrency. The opposite columns $J_i$ become $x_i=a_i S$ since they meet their respective rows on $S=0$. Write $a,b,c$ for the three offsets. Subtracting the products of the line equations and dividing by S gives A as

$$F=a yz+b xz+c xy-S(abz+acy+bcx)+abcS^2.$$

This nonzero conic passes through the six distinct off-diagonal points and therefore is the original A. The **Euclidean** line at infinity L has pairwise different coefficients since each diagonal center is finite. Rescale it to

$$L=(u+1)x+(u+t)y+uz.$$

In particular $t\ne 0,1$. Also $u,u+1,u+t$ are nonzero since the three row vertices are finite. Concentricity makes B and C respectively $F+kL^2$ and $F+hL^2$, with $k,h$ distinct and nonzero. Evaluating at the diagonal centers on $S=0$ gives

$$a=kt^2,\qquad b=k,\qquad c=h(1-t)^2.$$

Thus only k,h,t,u remain. The conic and L determine Euclidean structure up to similarity: in the chart $L=1$ the definite quadratic part of F gives the metric up to scale and sign. Its center is the apex. Reflecting the apex across each bisector recovers its outer site.

## The fourth column and a quadratic that cannot disappear

On row 0 take the second B point after its diagonal center. On row 2 take the second C point after its diagonal center. They determine column 3, called D. These points are distinct in any valid grid. For the conic f and a known point P, the second point on the line through P and Q is represented by

$$f(Q)P+(f(Q)-f(P+Q))Q.$$

The verifier uses an A point as Q. Throughout, removing a common polynomial factor from homogeneous coordinates is safe because the unshortened vector represents a well-defined point or line and cannot be zero in a realization.

The intersection of D and row 1 must be on C. Its residual factors as $(k-h)(F(e_0)+hL(e_0)^2)U/h$, where $e_i$ is coordinate vertex i. The removed factors are nonzero since $e_0$ is an intersection of two rows. The remaining U has degrees (4,2,12,6) in k,h,t,u respectively.

Here is why specialization cannot turn U into the zero polynomial in h. If all three coefficients vanished, their three pairwise resultants in k would vanish. Remove known nonzero factors and first suppose

$$p=(t^2+1)u+t^2+t\ne0.$$

After also removing factors of p, the rational Gröbner basis of the three residuals reduces $u^2$ to zero, contradicting $u\ne0$. On $p=0$, substitute $u=-(t^2+t)/(t^2+1)$. The factor $k(1+t^2)-1$ is forbidden because it makes columns 0 and 1 concurrent with row 2. After removing it and powers of t and $t-1$, the resultant in k of the first two specialized coefficients has only factors

$$t,\quad t-1,\quad t+1,\quad t^2+1,\quad 3t^2+2t+1.$$

The new real possibility $t=-1$ would give $u=0$. Thus h has at most two values once k,t,u are fixed.

## Rational apex substitution and mixed collisions

Instead of introducing Cartesian coordinates for the outer sites, implement the rational elimination of [FanUnique](FanUnique.md) in the circumcenter plane. Let H be the polarization $H(P,Q)=F(P+Q)-F(P)-F(Q)$. Substitute the pole Z of L with respect to F, computed by solving $H(Z,\cdot)\propto L$. This is the circle center. Define

$$G(P,Q)=H(P,Q)L(Z)-L(P)H(Z,Q),\qquad W(P,Q)=\det(Z,P,Q).$$

On $L=1$ these give the centered scalar product and signed area up to separate nonzero constant factors. For arbitrary representatives each scales bilinearly. If P is the intersection of two bisectors, the direction from Z to P is perpendicular to the corresponding outer edge.

The unique design contains the blocks $I_i,I_j,J_i,J_j$ for all three pairs $i<j<3$, with line names also denoting their outer sites. For a side ab with completions d,e, take P,Q,R,S to be the intersections for edges ad,ae,bd,be respectively. The signed angle identity of [FanAngles](FanAngles.md) requires

$$G(P,R)W(Q,S)+W(P,R)G(Q,S)=0.$$

For each of the six sides per block, take the resultant of this equation with U in h. Remove only factors known nonzero: k,h,$k-h$,t,$t-1$,u,$t+u$, $L(I_0\cap J_1)$ and the value of C at $e_1$ divided by h, as applicable. Call the resulting polynomials in k,t,u the projections.

| Block indices | Degrees in k in verifier order |
|---|---|
| 01 | 16, 18, 26, 26, 22, 22 |
| 02 | 20, 20, 28, 26, 24, 26 |
| 12 | 20, 24, 28, 26, 26, 30 |

For each projection of block 01 the first six coefficients in descending k degree cannot vanish together. Strip factors t, $t-1$, $t+u$, u, $u+1$, $t^2+1$ from the nonzero coefficients. Their Gröbner basis over the rationals is [1]. Thus k has at most 130 possibilities over all six choices for any admissible t,u.

For two different blocks, each pair of projections has a nonzero resultant in k as a polynomial of t,u. The verifier proves this by specializing at **one** point $(3,7)$, checking that all k degrees are preserved and that all 108 cross-block pairs have constant polynomial gcd there. This is a certificate of nonidentity. It does not exclude roots elsewhere. Every realization must lie on the zero set of one of the 36 such resultants for blocks 01 and 02. This proves the proper curve bound.

The fourth row goes through the second B point of D and one of at most two C points on column 0. Thus the fiber bound is $130\cdot2\cdot2=520$. All equations describe semialgebraic choices, so finite fibers over these curves give dimension at most one.

## Reproduction and remaining equations

Run with the dependencies in [FanStructure.md](FanStructure.md) plus python-flint 0.9.0 and SymPy 1.14.0.

```sh
python FanPascal.py --export output
```

[FanPascal.py](FanPascal.py) checks the code and design mapping, Gröbner bases and degree-preserving coprimality certificates. This is a computer-assisted argument outside Lean. Omitting the export skips only the optional generation of residual equations.

The export writes `pascal.json` with integer polynomials in k,h,t,u using caret for powers. In the block lists, indices 0 through 2 denote rows and 3 through 5 denote columns. For each last row the three-by-three coefficient matrix acts on $(r^2,rs,s^2)$, where the fourth row passes through the second B point of D and $(r,s,0)$. Its determinant must vanish. The two expanded determinants have 95,671 and 53,705 terms respectively. Even a vanishing determinant does not ensure a valid line. The nullspace must contain a real nonzero vector of the indicated form, and the remaining grid, general position, collision and coverage tests still apply.
