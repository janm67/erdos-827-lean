# Five-set coverage in the one-hole orthocentric grids

Consider the stopped-grid model of [FanElimination.md](FanElimination.md). Write 0 for the apex. A cell gives the squared circumradius of 0, the row site and the column site.

| | x | y | u | v |
|---|---|---|---|---|
| i | B | B | T | T |
| j | B | B | C | C |
| k | T | T | C | C |
| L | T | C | B | ? |

The last two entries may be interchanged. The question mark means the radius lies outside the three colors. Assume general position, distinct colors, the orthocentric and rectangle identities, the off-palette face radius, and a shared-side collision in each four-site block as before.

**Claim.** Both five-sets $\{0,i,j,L,u\}$ and $\{0,i,j,L,v\}$ have ten distinct circumradii. In particular neither five-set can meet the counterexample requirement of a repeated radius. The claim is conditional on the local hypotheses. It makes no assertion that a particular ordering is realizable.

| Increasing order | Code in FanCases.txt |
|---|---|
| BCT | 0011002212032211 |
| BTC | 0011001212201223 |
| CBT | 0011002213022211 |
| CTB | 0011002211222301 |
| TBC | 0011021121022302 |
| TCB | 0011012322002211 |

The verifier checks the code mapping by permutations and transposition. It tests both assignments of u and v for each order because the coordinate convention fixes their signs.

## Row collision

Use the coordinates and polynomial conventions of [FanCoverage.md](FanCoverage.md). The common face radius is normalized to 1. We need Y for Ly at C and one equation S for the B hit, either U for Lu or V for Lv. The missing cell supplies no equality.

1. A collision on ij, ik or jk would make L concyclic with 0 and the two endpoints. Indeed the center of ijk is $(i+j+k)/2$. For side ij the only other center of that radius is $(i+j-k)/2$, the center of 0ij. The first circle is forbidden by the four row sites and the second by the apex and three row sites. The same argument applies to the other two sides.
2. On iL the only remaining factor is W from FanCoverage. This gives the collision on 0L with u,v, forcing the missing cell to have radius B.
3. On kL one factor is $m-1$. At $m=1$ the coordinate formula gives $L=2K$, on the circle through 0,i,j centered at K. For each other factor and either S, the script checks that its m-resultant with Y or S has only nonzero factors.
4. Only jL remains. Denote its sole reduced factor by R. We impose Y,S,R and one of the six column factors Z. The units removed throughout include the factors of the three color differences and of B minus 1 and C minus 1, all nonzero by hypothesis.

## Projection and exceptional cases

Eliminate m in the pairs (R,S), (Y,S), (R,Y) to obtain the unique remaining factors A,F,G. Take the gcd of the H-resultants of (A,F) and (A,G). The dimension argument in FanCoverage applies with R replacing W and S replacing U. The leading H coefficient of F is nonzero at valid parameters, checked by factorization. For fixed valid p,q,H the equation S cannot vanish identically in m, since the T circle traced by L differs from both candidate B circles through 0 and the hit site. Hence the projection cannot be an isolated point missed by the gcd.

* For $q=p\pm2$ and $q=-p\pm2$ substitute first. Remove only factors dividing specialized units and intersect all six pairwise H-resultants of A,F,G,Z by univariate gcd. The surviving factors force $pq(p-q)(p+q)=0$. For V also check $q=-2$, where $p=-4$ was already handled on $q=p+2$.
* For every column choice the H-resultant of A,Z gives a single remaining factor N after the excluded lines are removed.
* Two nonlinear curves remain from the gcd. The main curve M has bidegree (24,22) for U and (30,27) for V. The other curve has degree four for U and three for V.

### Why the extra curve needs a separate check

Write X for the monic quadratic in H left from B minus C. On the extra curve the H-resultants of X with A,F and A+F all vanish, as verified by exact division. Since X is monic, each shares a finite root with X. They must include a common root of X,A,F. Otherwise A and F vanish at disjoint roots of X, leaving no root for their sum.

A valid solution has $X\ne0$, so it would give a **second distinct common root** of A and F. The Sylvester matrix would then have nullity at least two by evaluation at the two roots. All cofactors vanish, so in particular the p-derivative of its determinant vanishes. The verifier reduces this derivative modulo the extra curve, eliminates q against the curve, and intersects with the p-projection from N and the same curve. The remaining small factors have no admissible real solutions. This check prevents a coincident-color solution from hiding another solution with distinct colors.

### Main curve

Factor the q-resultant of M,N over the rationals. For a linear p-factor, specialize M,N at its rational root and check that all common q-roots lie on forbidden or already treated lines. For quadratic factors use exact real-root counting. For each larger irreducible factor use the [lying-over certificate in FanCoverage](FanCoverage.md) with the following lists of relations.

* For q use M,N.
* For H use A,F,G,Z.
* For m use Y,S,R.

Each step checks preservation of a positive degree in at least one relation. A constant gcd excludes that factor. Otherwise a linear gcd fixes the next residue. At every complete residue tuple both sets of ten squared radii must be defined and pairwise distinct. One successful prime and residue root suffices per irreducible factor. Failed candidates establish nothing and the program aborts if it cannot certify a factor.

## Reproduction and results

Run from the repository root with the dependencies in [FanElimination.md](FanElimination.md). The verifier uses exact polynomial arithmetic and can take several minutes. This is a computer-assisted proof outside Lean.

```sh
python FanHole.py
```

For separate runs use `python FanHole.py U` and `python FanHole.py V`. U puts the B hit at u and the hole at v. V reverses them. Output labels 0,1,2,3 stand for x,y,u,v. The table shows the two larger irreducible p-degrees per branch, first the one forcing both five-sets to have distinct radii, then the inconsistent one.

| Common side | U distinct | U inconsistent | V distinct | V inconsistent |
|---|---:|---:|---:|---:|
| xy | 72 | 790 | 92 | 1412 |
| xu | 109 | 1117 | 136 | 1979 |
| xv | 108 | 1118 | 149 | 2014 |
| yu | 115 | 1126 | 149 | 2055 |
| yv | 111 | 1104 | 137 | 1943 |
| uv | 72 | 780 | 92 | 1382 |

The two interpolation routines compute exact resultants by evaluating p at consecutive integers while preserving the eliminated degrees. For degrees a,b in the eliminated variable of weight w, with weighted total degrees D,E and all other weights one, the p-degree is bounded by $bD+aE-wab$. Indeed every Sylvester determinant term uses b coefficients from the first polynomial and a from the second. Their eliminated exponents sum to ab by the column permutation. The verifier takes the minimum with the ordinary bound from the separate p-degrees, uses one more sample than the bound, and checks exact division in the Lagrange formula. Here w is 2 for H and 1 for q.

Together with the three TCBT and six TCBB exclusions, this covers all 15 overlapping grids in the exploratory list. The argument does not assert that every grid contains such an overlap or that the original problem is solved.
