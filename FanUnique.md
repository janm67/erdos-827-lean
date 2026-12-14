# The outer sites determine the apex

Fix the eight **labeled** outer sites and a code from the 1,074 survivors of [FanApex](FanApex.md). Assume the two-block general position, palette and five-set hypotheses there, including exactly 12 mixed pairs. If a valid apex exists, it is unique and can be recovered by rational operations on the outer coordinates. This is a necessary condition. Existence for any of the surviving codes remains open.

The proof below strengthens the use of the four-row minors in FanApex. It gives an elimination procedure without assuming any particular four-by-four minor is nonzero. The 108 full codes with one matching bijection are included. [FanAngles](FanAngles.md) gives a separate filter on their possible shared sides.

## First coordinate

Call a repetition in line i at partners j,k a hit. For complex coordinates put

$$P_{jk}(z)=(z-j)(z-k),\qquad H_{i;jk}(z)=\det(P_{jk}(z),P_{jk}(i)).$$

Every hit gives $H_{i;jk}(A)=0$ by [FanApex.lean](FanApex.lean). A corner is a cell ij involved in both a row hit at i with partners j,k and a column hit at j with partners i,h. There is a corner in 1,072 codes.

Normalize i to 0 and j to 1 by the complex similarity $z\mapsto(z-i)/(j-i)$. Write the apex as $X+\mathrm{i}Y$, with $Y\ne0$. Both corner equations vanish at 0 and 1, so each has form

$$a(X^2-Y^2-X)+(bX+c)Y=0.$$

They are independent. Indeed the quadratic part of H has invertible Hessian since $P_{jk}(i)\ne0$, and its unique center is $(j+k)/2$ by completing the square. Proportional equations would imply $j+k=i+h$. That parallelogram gives a collision on each diagonal by the half-turn, repeating a mixed support, forbidden at 12.

Write d,e,f for the second coefficients. Eliminating the first term gives

$$(ae-db)X=dc-af.$$

The coefficient cannot vanish in a realization. If it did, both minors involving the first column would vanish. Either the rows would be proportional or $a=d=0$, in which case $bX+c=eX+f=0$ also makes them proportional. Thus X is rationally determined. Two corner edges with a common endpoint already suffice to determine the apex by two independent projections, since their directions cannot be parallel.

## Second coordinate, including singular cases

Substitute X into **all** hit equations in this same frame. Choose a corner equation $pY^2+qY+r=0$ with $p\ne0$. With any other equation $uY^2+vY+w=0$ we have

$$(pv-uq)Y=ur-pw.$$

We prove some coefficient on the left is nonzero. Otherwise every polynomial is proportional to the first, possibly zero, since all have the root Y. The second root T is real, with $YT=X-X^2$ by the corner form. Put $B=X+\mathrm{i}T$. All hit equations vanish there, counting multiplicity.

The finite checks below certify two properties for each corner code.

1. For each old vertex v, there is a hit at i with partners j,k avoiding v for which v does not have a hit at j,k.
2. Join each pair of partners j,k and each corner edge i,j in a graph on the eight outer vertices. Some component has at least five vertices.

If B equals an old vertex v, property 1 gives $H_{i;jk}(v)=0$. This forces a mixed collision with side iv. When v is on the partners' side this is a forbidden 3+1 support. Otherwise the shared-partner theorem applied with i as the common site forces a hit at v, again impossible.

For every graph edge m,n the two products $P_{mn}(A),P_{mn}(B)$ are parallel. For partner edges this follows from the hit. For corner edges, first consider the chosen corner 0,1. Its product at A is

$$A(A-1)=Y(-(Y+T)+\mathrm{i}(2X-1)),$$

and the formula at B exchanges Y and T. For another corner, both points satisfy the two corner equations in its own normalized frame. If B lies on its real axis, the equation with nonzero quadratic coefficient forces B to be an endpoint, already excluded. Thus both points have the same first coordinate in this frame, and the same product argument applies.

For $A\ne B$ label each vertex m by $g_m=\arg((A-m)/(B-m))$ modulo π. Along every edge $g_m+g_n=0$. Hence a connected component has at most two labels. Three vertices with the same label would lie with A and B on one circle or line by the directed-angle criterion. This contradicts general position of A and the outer vertices. Property 2 forces such a triple.

For $A=B$, all hit polynomials have a double root along the vertical direction D of the chosen frame. Their derivatives imply $P'_{mn}(A)D$ is parallel to $P_{mn}(A)$ for partner edges. For any corner the projection identity holds to first order as well: the linear combination of the two equations is Y times a nonconstant affine function of X in that frame. Its derivative vanishes, forcing D vertical there. The corner quadratic then has a double root, so $Y^2=X-X^2$ and the derivative of the corner product is parallel to the product. Now use $g_m=\Im(D/(A-m))$. The product rule again gives $g_m+g_n=0$. A fixed label describes a circle through A or a line through A, as seen by multiplying by $|A-m|^2$. The same triple contradiction applies. This proves rational recovery of Y.

## Two codes without corners

The exceptions to the corner construction are `0012120121203102` and `0012120121203210`. Each has hits with partner pairs jk, jl, jm for a common j and three distinct other sites. Dividing the products for the first two hits fixes the direction modulo π of $(A-k)/(A-l)$ from the outer sites. The first and third similarly fix the direction of $(A-k)/(A-m)$. These give circles through k,l and k,m respectively. Neither degenerates to a line by general position. The circles are distinct since A,k,l,m cannot be concyclic. Both contain k and A. Inverting about k gives two distinct lines meeting at the image of A, so their intersection and inversion recover A rationally.

## Verification boundary

[FanUnique.py](FanUnique.py) checks the finite hypotheses on the previous CSV. Among the 108 codes there are 96 with two corner edges sharing a vertex and 12 with disjoint corner edges. Among all 1,074 there are 928 and 144 respectively, plus the two star cases. The written proof uses only the graph properties and geometry above.

[FanUnique.lean](FanUnique.lean) checks the algebraic projection, recovery, second-root and corner-product identities. The graph argument and geometric deductions are outside Lean. Build FanPolynomial as in [FanPolynomial.md](FanPolynomial.md), then run

```sh
LEAN_PATH="$PWD" lean FanUnique.lean
python FanUnique.py
```
