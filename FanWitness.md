# Four realizations of the TCBB grid

The nine-site equations from [FanElimination.md](FanElimination.md) admit solutions in four of the six TCBB orders. Even requiring two marked sites and three rich stopped fans on 37 sites does not eliminate these four orders. **Each construction fails the global counterexample condition already on the original nine sites.**

The letters in the first column are in increasing order. The numbers are approximate squared radii after normalizing the orthocentric face radius to 1. The collision side is in the column block.

| Order | FanCases code | B | C | T | Side |
|---|---|---:|---:|---:|---|
| BCT | 0011002212002211 | 0.944726 | 0.967751 | 1.029359 | xy |
| BTC | 0011001212201220 | 4.737973 | 50.543784 | 6.052106 | xy |
| CBT | 0011002211022211 | 0.685892 | 0.217739 | 1.826650 | yv |
| TCB | 0011012222002211 | 13.868229 | 3.266989 | 1.566667 | xy |
| CTB | 0011002211222201 | | | | Open |
| TBC | 0011021121022102 | | | | Open |

Run `python FanWitness.py` with the dependencies in FanElimination.md. The proof uses exact polynomial identities, Arb interval arithmetic via python-flint 0.9.0, and the Brouwer fixed point theorem. It is not Lean-certified. The search used to find starting values is unnecessary for verification.

## Why the two B constraints leave room for solutions

Use apex 0 and the coordinates from FanElimination. In column order x,y,u,v the rows i,j,k,L are BBTT, BBCC, TTCC, TCBB. The first twelve entries and Lx are rational identities checked by core(). For the three remaining entries use

* Y for Ly at C,
* U for Lu at B,
* W for the collision on 0L with completions u,v.

For distinct noncollinear triples, reality of $(A-R)(A-S)/((B-R)(B-S))$ implies equal circumradii on the common side AB by the sine rule. Conversely equal radii imply reality when concyclicity is excluded. Thus W and U give Lv at B. Crucially, after removing nonzero factors, **the same W gives the row collision on iL with completions k,j**. The script checks this factor identity directly. The second B hit therefore supplies a required collision that might otherwise appear to be an independent constraint.

Add the column collision in the table. These four polynomials in $p,q,H,m$ form the map F used for verification. A zero of each selected factor annihilates the corresponding cleared numerator. All original denominators are nonzero by $H<0$, the coordinate formulas and the general position checks. This approach avoids having to lift roots of projected resultants.

## Existence check

The script refines each seed with five Newton steps at 384-bit precision. Only the resulting dyadic center t matters. It forms an interval box X around t with nominal coordinate radius $10^{-40}$ and a fixed dyadic matrix A approximating the inverse Jacobian. The checks are

$$0\notin\det(A),\qquad t-AF(t)+(I-A J_F(X))(X-t)\subset\mathrm{int}(X).$$

Here the determinant test uses an interval enclosing the determinant. The mean value bound shows that the continuous map $z\mapsto z-AF(z)$ sends X into itself. Its fixed point has F zero because A is invertible. No uniqueness claim is needed.

Interval evaluation over the whole box verifies the strict ordering, all forbidden internal radii, noncollinearity and absence of concyclic quadruples. The extra interval overlap checks on the grid are consistency tests only. Equalities follow from the polynomial argument.

## Extension and obstruction

Add marked sites $(2+3i)/17$ and $(-3+4i)/19$ with i here denoting the imaginary unit. For each marked w and squared radius r in the palette, take both centers

$$o=\frac{w}{2}\left(1\pm i\sqrt{4r/|w|^2-1}\right).$$

Add one point $o(1+z/\bar z)$ per center using $z=13+ni$ with n the current site count. The point lies on that circle through 0,w. Add fourteen more sites $(n+5,n^2+3n+7)$ for n from 1 to 14. The verifier checks all 7,770 triples and 66,045 quadruples of the resulting 37 sites and excludes every additional palette incidence at the apex. The four new edges per color give fan sizes **10, 9, 9** for B,C,T respectively. Every edge either goes between the two blocks or touches a marked site, as required for stopping.

Both $\{0,i,j,L,u\}$ and $\{0,i,j,L,v\}$ have ten pairwise distinct squared circumradii in all four boxes. Adding sites cannot change those triangles. Any global counterexample must therefore satisfy an additional equality on each of these two five-sets. These are useful constraints even before extending the configuration.

## Remaining orders

The radius formulas imply that CTB requires $pq>0$ and $|p|>|q|$. TBC requires $pq<-T$ and $|p|<|q|$. Indeed the signs of B minus T and C minus T are those of $q(p-q)(pq+T)$ and $-p(p-q)(pq+T)$. The script also checks that after clearing positive denominators B minus C is

$$4(T-1)(p^2-q^2)(pq+T)\,[pq(p^2-pq+q^2-2H-2)+T^2].$$

When $s=-pq>T$, the expression multiplying pq in the brackets is at least $3s-2H-2>T$, making the brackets negative. This gives the TBC magnitude restriction. Numerical searches in these two regions did not yield certified examples. Neither order has been excluded.

[Five-set coverage](FanCoverage.md) now forces both rainbow subsets for every realization of this grid. The two open orders in the table concern local realizability only.
