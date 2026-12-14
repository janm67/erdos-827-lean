# TCBB forces two five-sets with distinct circumradii

**Result.** In the nine-site model below, each of $\{0,i,j,L,u\}$ and $\{0,i,j,L,v\}$ has ten pairwise distinct triangle circumradii. Consequently no TCBB grid of any of the six radius orders can occur in a configuration in which every five-set has a repeated circumradius. Either five-set alone suffices for the contradiction.

This is a computer-assisted argument over the reals. The symbolic elimination and modular certificates have not been formalized in Lean. The four local constructions in [FanWitness.md](FanWitness.md) remain valid. The new result applies to **all** realizations, without assuming that any particular ordering is feasible.

## Hypotheses and reproduction

Take nine distinct planar sites in general position (no three collinear and no four concyclic). A cell records the squared circumradius of the apex 0 and its row and column sites.

| | x | y | u | v |
|---|---|---|---|---|
| i | B | B | T | T |
| j | B | B | C | C |
| k | T | T | C | C |
| L | T | C | B | B |

Use the stopped-grid hypotheses of [FanElimination.md](FanElimination.md), including the orthocentric and rectangle identities proved in FanPolynomial. B,C,T are distinct and the orthocentric face radius is outside the palette. The four column sites must have a shared-side collision, meaning that two triangles on one common side have equal circumradii. The proof needs no separate row collision.

After installing the dependencies in FanElimination.md, run from the repository root

```sh
python FanCoverage.py
```

The computation starts from the original rational coordinates. It imports the polynomial construction in FanWitness but uses no numerical seeds, witness boxes or precomputed resultants. Tested with python-flint 0.9.0. Assertions must be enabled.

## Projection

Use the parameters $p,q,H=h^2<0,m$ from FanElimination. The letter H is the third polynomial slot after compression. The following equations are necessary.

* Y,U,V impose the hits at Ly, Lu, Lv respectively.
* W is the signed collision equation on 0L with completions u,v. It follows from the equal B hits and nonconcyclicity.
* One of the six column factors Z vanishes, indexed by the common side in the order x,y,u,v.

For the signed equation on side AB with completions R,S see FanElimination. The script factors the cleared numerator and checks that only one factor remains for each equation. Excluded factors come from nonzero sites, denominator norms, $H<0$ and distinct colors. In particular $pq+1-H$, $p$, $q$ and $p\pm q$ cannot vanish.

Eliminate m in the pairs (W,U), (Y,U), (Y,W), retaining the unique remaining factors A,F,G respectively. Here extra removable factors divide the numerator of B minus C or are positive denominator factors or already known nonzero. Compute

$$D=\gcd(\operatorname{Res}_H(A,F),\operatorname{Res}_H(A,G)).$$

**Why the multivariate gcd is valid here.** Two bivariate polynomials can vanish at an isolated point away from their gcd. This step requires an additional argument given below.

Fix an actual solution. In the complex polynomial ring in p,q,H,m take a minimal prime over (Y,U,W) contained in the maximal ideal of this point. It has height at most three by [Krull's height theorem](https://stacks.math.columbia.edu/tag/00KD). Use the domain modulo that prime. The m-resultants vanish there. Every factor removed in forming A,F,G is nonzero at the point, so A,F,G vanish in the domain too.

Suppose D is nonzero at the point. Both H-resultants divided by D then vanish in the domain. These quotients are coprime in p,q, so p and q are constants there. Indeed eliminating either variable from two coprime bivariate polynomials yields a nonzero polynomial in the other, or one uses a univariate equation directly. A has degree seven in H with nonzero **constant** leading coefficient, checked by the script. Thus H is also constant.

At these fixed real parameters U cannot vanish identically in m. Otherwise the uncleared Lu radius equation would hold at every nondegenerate position of L on its T circle. There are infinitely many such positions, whereas at most two circles of squared radius B pass through 0 and u. Each meets the T circle in finitely many points because B differs from T. Therefore m would be constant as well. The prime would be the point ideal of height four, a contradiction. It follows that D vanishes. This argument uses only the three equations Y,U,W before imposing the column collision.

## Branches

Apart from nonvanishing factors, D gives two lines $q=p\pm2$ and a single factor M of bidegree (17,14).

1. On either line substitute first, stripping powers of $(p\pm1)^2-H$ with the matching sign. These values are positive. The univariate gcd of the H-resultants for (A,F) and (A,Z) has only factors of $pq(p+q)$ after substitution. None can vanish.
2. On M, factor the H-resultant of A,Z for each column choice. The factors left after known exclusions are a possible $p-1$, a possible $p+q+2$ on side yv, and a main factor N. Check $p=1$ directly. On the extra line substitute $q=-p-2$ into M. The nonlinear degree-11 factor fails the modular consistency check below.
3. For M,N eliminate q. Apart from $p=0$, the linear factors can give only $p=-3,-2,1,2$. At each relevant value specialize first and take the univariate gcd in q of M and the H-resultants for (A,Z) and (F,Z). Its factors require $q=0$ or $q=\pm p$, all excluded.
4. Factor the remaining univariate projection over the rationals. The table gives degrees of irreducible factors, not counts of real configurations. The table rows are choices of collision side, independent of the order of the three colors.

| Column side | Forces both sets rainbow | Inconsistent |
|---|---:|---:|
| xy | 48 | 423 |
| xu | 71 | 606 |
| xv | 77 | 619 |
| yu | 78 | 627 |
| yv | 71 | 590 |
| uv | 44 | 403 |

## Why a modular check proves a characteristic-zero exclusion

Let d be the primitive irreducible factor satisfied by p. A chosen root of d modulo a prime gives a homomorphism from $\mathbb Z[p]$ to the prime field by Gauss's lemma. The code checks primality and the root. To extend this map, adjoin q, then H, then m using these lists of relations in order.

* M,N for q, replacing N by $p+q+2$ on the extra line.
* A,F,G,Z for H.
* Y,U,W,V for m.

At each step at least one polynomial of positive degree keeps its full degree after reduction. Invert its leading coefficient in the current domain. The residue map still exists and the next coordinate is integral over this localization. By [lying over](https://stacks.math.columbia.edu/tag/00GH) the map extends to the enlarged domain with values in an algebraic closure of the finite field. Therefore the next residue must be a common root of all the reduced equations. A constant gcd is a contradiction. A linear gcd forces a unique residue, still in the prime field. The script checks that these are the only cases encountered. This leading-coefficient test is essential since a naive reduction could lose a denominator.

For a surviving tuple evaluate the original coordinates in the two-dimensional algebra with $h^2=H$ over the residue field. Conjugation negates h. Inverses use the conjugate divided by the norm. For differences $a=a_0+a_1h$ and $b=b_0+b_1h$ from a common vertex the squared radius is

$$\frac{N(a)N(b)N(a-b)}{-4H(a_0b_1-a_1b_0)^2},\qquad N(a)=a_0^2-Ha_1^2.$$

Every denominator is checked invertible. This calculation reduces rational functions in p,q,H,m, so it works even if H is a square in the residue field. Equality of any two original squared radii would give equality after reduction. The verifier finds ten distinct residues for each five-set, thereby excluding all 45 possible equalities in each set at once. It repeats every modular certificate with a second prime.

The three earlier TCBT exclusions and these six TCBB exclusions leave six one-hole cases among the 15 overlaps. No other grids or the full Erdős problem are settled by this calculation.
