# Four parameters are sharp for eight, nine and ten sites

A **rainbow five** has ten distinct triangle circumradii. Assume distinct sites, no three collinear and no four concyclic. The **shape rank** is the transcendence degree over $\mathbb Q$ of the coordinates after normalizing two sites to $(0,0)$ and $(1,0)$ by an orientation-preserving similarity.

**Theorem 1.** For each of 8, 9 and 10 sites, the maximum shape rank with no rainbow five is **four**. The lower bound below is elementary. The upper bound is the earlier [seven-site extension theorem](SevenExtension.md).

**Theorem 2.** Let $P(t)=(t,1/t)$ and take the eight sites $P(\pm t_i)$ for four algebraically independent positive real numbers $t_i$. The following assertions also hold for the specific algebraic example in Section 1.

* Every additional site preserving general position and the absence of a rainbow five lies on the same hyperbola.
* The possible ninth sites form disjoint opposite pairs. Two such sites can be added together exactly when they are opposite. Thus a ninth site forces a unique tenth if the set is to be extended, and **no eleventh site is possible anywhere in the plane**.
* The number of pairs for independent parameters can be $19,21,23,25$ or $27$, and all five values occur. The exact example has 23 pairs.

**Theorem 3.** A set of at least 11 sites on any one nondegenerate rectangular hyperbola with no rainbow five has shape rank at most **three**. This statement does not require the sites to come in opposite pairs.

Theorems 2 and 3 use the [finite calculation](TenSites.py) justified below. These conclusions leave open whether a different planar construction can attain rank four on 11 sites. In particular we have not proved the 37-site theorem.

## 1. Construction and exact example

On $xy=1$ the squared parameter of $P(t)$ is $t^2$. The [hyperbola formula](Hyperbola.md) for three distinct sites with squared parameters $X,Y,Z$ is

$$
4R^2=F(X,Y,Z)=\frac{(1+XY)(1+YZ)(1+ZX)}{XYZ}.
$$

Indeed the squared distance between $P(a)$ and $P(b)$ is $(a-b)^2(1+a^2b^2)/(ab)^2$ and the signed double area of $P(a),P(b),P(c)$ is $(b-a)(c-a)(c-b)/(abc)$. This also rules out collinear triples. Four distinct sites are concyclic exactly when the product of their **signed** parameters is 1. A circle equation on the chart, multiplied by $t^2$, becomes a monic quartic with constant term 1. Conversely the monic product with the four given roots has this form when their product is 1, so it gives a circle through them.

Choose squared parameters with

$$
1<D<B<A<C.
$$

There is a unique $E>C$ satisfying

$$
F(A,B,C)=F(A,D,E).
$$

For positive inputs the difference identity is

$$
F(a,b,d)-F(a,b,c)
=\frac{(1+ab)(d-c)(abcd-1)}{abcd}.
$$

In particular $F$ increases strictly in each variable on $(1,\infty)^3$. At $E=C$ the right side of the desired equality is too small, and it tends to infinity as $E$ grows. The equation for $E$ is quadratic after clearing denominators.

For each of $A,B,C,D,E$ use both sites $P(\pm\sqrt X)$. Their signed parameters all have magnitude greater than 1, so the ten sites are in general position. Any five containing an opposite pair have a repeat by swapping the two members in a triangle on two other sites. Otherwise the five use all five squared parameters, and the displayed equality supplies the repeat. Delete either or both members of the last pair for nine or eight sites.

An exact example uses

| $A$ | $B$ | $C$ | $D$ | $E$ | Common $4R^2$ |
|---:|---:|---:|---:|---:|---:|
| $2$ | $8/5$ | $3$ | $10/9$ | $4$ | $1421/80$ |

Here the first eight sites are the four pairs for $A,B,C,D$. All ten sites have algebraic coordinates. This example certifies the incidences. To attain rank four, choose $A,B,C,D$ algebraically independent in the open region above.

### Recovering the four parameters after normalization

In complex notation let the normalized sites be $\alpha(t+i/t)+\beta$. The midpoint of any whole opposite pair recovers $\beta$. For one point of each of the first four pairs put $w=(z-\beta)^2$. Then

$$
\alpha^{-2}w=X-X^{-1}+2i.
$$

The equations $\operatorname{Im}(u w)=2$ from two distinct squared parameters determine the real and imaginary parts of $u=\alpha^{-2}$ by a nonsingular linear system. Indeed $X-X^{-1}$ is strictly increasing on positive inputs, so the two values on the right are not real multiples. Now $X$ is algebraic over the normalized coordinates from $X^2-\operatorname{Re}(uw)X-1=0$. Hence the first four parameters still give rank four. Conversely all coordinates are algebraic over those four parameters. This proves Theorem 1.

## 2. The possible fifth squared parameters

Let $S=\{A,B,C,D\}$ be four independent positive squared parameters, or the first four squared parameters of the exact example. The four scores from triples of $S$ are distinct. For independent parameters this follows by varying one entry. For the example it is checked exactly.

Suppose a fifth distinct squared parameter $X$ occurs on the hyperbola. Use one site of each squared parameter. A repeat is necessary. There are two types.

1. For a common side the difference formula implies that the four squared parameters involved have product 1. The equality cannot be confined to $S$. This gives four linear factors $Xabc-1$, one per triple of $S$.
2. For one common vertex the triangles together use all five parameters. There are 15 comparisons, from five choices of common vertex and three partitions of the remaining four. For each, multiply the difference of the two scores by $X$ to get a quadratic $q_j(X)$. For example, $X F(a,b,X)=(1+ab)(1+aX)(1+bX)/(ab)$.

Write

$$
Q(X)=\prod_{j=1}^{15} q_j(X),\qquad
G(X)=Q(X)\prod_{\{a,b,c\}\subset S}(abcX-1).
$$

The calculation in Section 4 checks that $G$ has degree 34, is squarefree and has no root in $S\cup\{0\}$. Every fifth value must be among its roots.

### No sixth distinct value

If two distinct new squared parameters $X,Y$ occur, then for every triple of $S$ the five values consisting of that triple and $X,Y$ must give a repeat. The program checks this necessary condition on **all** roots of the reduced $G$, since every factor splits in the quadratic extension of the prime field. The counts agree in all three runs.

| Number of the four triples giving a repeat | Number of unordered pairs of roots |
|---:|---:|
| 0 | 375 |
| 1 | 144 |
| 2 | 6 |
| 3 | 36 |
| 4 | 0 |

All $\binom{34}{2}=561$ pairs are included. Section 4 explains why distinct proposed values cannot become equal in this check. Thus at most five squared parameters can occur on the curve in the presence of the four specified values.

Every real nondegenerate rectangular hyperbola is similar to $xy=1$, by taking its perpendicular asymptotes as axes and rescaling. If the squared parameters of a set on this chart have transcendence degree at least four, choose four algebraically independent ones from them. There can then be at most five distinct squared parameters, hence at most ten sites. If the degree is at most three, the chart coordinates are algebraic over that field and normalization cannot increase their degree. This proves Theorem 3.

## 3. Why an extra site must be on the hyperbola

Here we use all four opposite pairs. Choose one sign from each pair to form a transversal of four sites. It has no repeat. A new point $Y=(x,y)$ must give a repeat with **every** transversal. It suffices to use the eight with an even number of minus signs, grouped into four pairs of opposite transversals. Index signs by a four-bit mask, with bit 0 for $A$ and bit 3 for $D$.

### Polynomial comparison

For each transversal take the 39 comparisons that involve the new point, discarding the six between fixed triangles. For triangles on side $u v$ with completions $p,q$, use the determinant

$$
[(u-p)(u-q),(v-p)(v-q)],
$$

with complex multiplication and the real planar determinant, as in the [signed cotangent argument](FiveParameters.md#when-neither-triangle-has-a-private-mobile-site). Its vanishing is necessary in general position. For triangles with just one common vertex use cross multiplication of their squared-radius formulas. The degrees in the moving point are respectively 2, 4 and 6 for the shared-side, one-moving-triangle and two-moving-triangle tests.

Use the same projective change as in [SevenExtension.md](SevenExtension.md#3-equations-for-a-single-extension), writing

$$
T=\frac{x+\lambda y}{1+\mu y},\qquad V=\frac{y}{1+\mu y}.
$$

The two projection parameters are chosen algebraically independent over the proposed configuration. Homogenize each witness polynomial and substitute $(T-\lambda V,V,1-\mu V)$. For each of the $39^2$ choices of a witness on a transversal and one on its opposite, form their resultant in $V$. If an extra point exists, at least one such resultant per mask pair vanishes at its projected coordinate $T$.

### Removing roots that cannot represent an off-curve site

For the two circular points at infinity and eight signed base sites, use the forced multiplicities from the previous [projection calculation](SevenExtension.md#projection-and-forced-roots). At a common point of orders at least $r,s$ the resultant contains the corresponding projected linear factor at least $rs$ times, by the Sylvester determinant argument given there. The orders used here are as follows.

| Type of moving point | Finite sites, with order | Each circular point |
|---|---|---:|
| Shared endpoint | All three fixed sites in the comparison, order 1 | 0 |
| Completion | The two endpoints and the **opposite** of the fixed completion, order 1 | 1 |
| One common vertex | Each fixed site in a moving triangle, order 2 | 2 |

The extra order at the opposite completion follows from the sign invariance of $F$. The three fixed labels in that comparison are different. The signed determinant vanishes there because the four sites are in general position.

There is one more forced factor. When the two witnesses compare the **same** pair of triples sharing just one vertex, their restrictions to the chart agree as radius tests, since signs disappear. For each root $s$ of $q_j(s^2)$ both witnesses vanish at $P(s)$. Remove the projected quartic

$$
\operatorname{Res}_s\big(q_j(s^2),(s+\mu)T-s^2-\lambda\big).
$$

These four projected roots are simple and distinct from the ten points above. The program checks squarefreeness of the product of all 15 projected quartics and the ten linear factors. The roots are genuine common zeros of the cleared tests since $s$ is nonzero and $s^2$ differs from every base value. This argument also holds for complex roots using the polynomial formula.

If the proposed extra point is off the curve, none of the removed coordinates equals its projection. Indeed an identity between the projections of distinct points is impossible in independent $\lambda,\mu$, even after adjoining the algebraic roots of the quadratics. Thus the product of the residual resultants for **each** opposite pair must still vanish there.

| Masks compared | Degree of product | Degree of running gcd |
|---|---:|---:|
| 0 and 15 | 8,616 | 8,616 |
| 3 and 12 | 8,616 | 210 |
| 5 and 10 | 8,616 | 8 |
| 6 and 9 | 8,616 | 0 |

The final gcd is constant. By the specialization argument below this excludes every off-curve extension.

## 4. Justification of the finite computations

The tests use the following inputs. The first four numbers are reductions of the signed chart parameters $t_i$, **before** squaring.

| Run | Prime | Four chart parameters | $(\lambda,\mu)$ |
|---|---:|---|---|
| Independent | 1,000,000,009 | 1427, 31513, 13711, 409 | 137, 173 |
| Independent, second check | 998,244,353 | 991, 12071, 3517, 8231 | 271, 379 |
| Exact example | 1,000,000,009 | 291087696, 369428346, 257526493, 307856955 | 137, 173 |

For independent inputs the four $t_i$ are algebraically independent, as are their squares. Thus evaluation modulo the specified prime is a homomorphism on the polynomial ring in these inputs and the two independent projection parameters over the Gaussian integers, choosing a square root of $-1$ in the prime field. In the exact example first reduce the algebraic coefficients. In that case the four $t_i$ can be written

$$
\sqrt{2},\quad 2\sqrt{10}/5,\quad \sqrt{3},\quad \sqrt{10}/3.
$$

The square classes of $-1,2,3,10$ are independent over $\mathbb Q$ by signs and prime valuations. Equivalently, one can adjoin $\sqrt2,\sqrt3,\sqrt5,i$ independently, using $\sqrt{10}=\sqrt2\sqrt5$. Reduction is well defined by sending each radical to its chosen modular square root. The program checks the four squares and $5t_2=6t_4$ (indices starting at one). This determines a consistent choice for $\sqrt{10}$ and hence $\sqrt5$. The denominators 3 and 5 are units.

In each case localize at the kernel of evaluation, so coefficients with nonzero image are units. All divisions in the construction of the tests have unit denominators. A nonzero value in the sample proves nonvanishing at the original inputs. In particular degree, separability and coprimality assertions used above follow from nonvanishing of leading coefficients, discriminants and resultants. We next explain the two exclusions, which require more than counting points over a finite field.

**On the curve.** The leading coefficient of $G$ is a unit. After making it monic, adjoin all its roots. This is a finite module over the local ring and admits a simultaneous reduction to an algebraic closure of the finite field, as in the [finite-module argument](SevenExtension.md#every-proposed-extra-site-has-a-finite-image). Explicitly, the maximal ideal cannot generate the entire enlarged ring. Otherwise one could express its module generators in terms of themselves with coefficients in the maximal ideal, then use the determinant of the identity minus that matrix to annihilate the generators by a unit. Taking a maximal ideal in the resulting nonzero finite-dimensional quotient gives the required reduction.

The reduced polynomial is squarefree of the same degree, so no two roots can coalesce. No score denominator vanishes at the reduced roots. Therefore every time a repeat is required in characteristic zero the corresponding comparison survives simultaneously for the same two reduced roots. The quadratic extension used in the code contains all 34 roots. The absence of a compatible pair there proves the exclusion.

**Off the curve.** For two transformed polynomials of total degrees $d,e$ the resultant in $V$ has $T$-degree at most $de$ by the Sylvester determinant. The code checks that the degrees in $V$ remain $d,e$ and that every one of the $4\cdot39^2=6{,}084$ resultants has degree exactly $de$ in $T$ after reduction. Thus the leading coefficients are units. Dividing by the forced factors in Section 3 preserves this property because their leading coefficients are also units and the divisibility holds before reduction. In particular the computed quotients really are reductions of the characteristic-zero quotients. A common projected root of the four products would be integral over the local ring by the unit leading coefficient of the first product. Reducing as above would supply a common root of all four reduced products. The constant gcd precludes it.

## 5. All possible extensions of the four pairs

We now know that any further site must be on the hyperbola and only one new squared parameter is possible. It must be a positive root of $Q$. A root from the four linear factors alone would make the product of four distinct squared parameters equal to 1. Choosing signs among the complete base pairs would give a concyclic quadruple.

Conversely, take any positive root $X$ of $Q$ and add **both** $P(\sqrt X)$ and $P(-\sqrt X)$. Every five-set has a repeat, by the same two cases as in Section 1. To check general position only quadruples using a new site remain. A product-one violation would imply $Xabc=1$ for three old squared parameters, or $X^2ab=1$ for two old ones. Repeated labels are allowed when two opposite sites occur. The code checks $Q(1/(abc))\ne0$ and coprimality of $Q$ with $abX^2-1$ for every such choice from the doubled list. These nonvanishing tests transfer by Section 4. This proves that the graph of allowable extensions, joining two positions if they work together, consists exactly of one disjoint edge per positive root.

### Counting the edges

There are three comparisons with the new site as common vertex. For a partition $ab|cd$ of the four labels, the polynomial $X(F(a,b,X)-F(c,d,X))$ has leading coefficient $ab-cd$ and constant term $1/(ab)-1/(cd)$. These have opposite signs, giving exactly one positive root. The full degree check excludes equality of the products.

The other twelve comparisons split into four groups of three by the old shared label $a$. A comparison in this group asks for $F(a,b,X)=F(a,c,d)$, where $b,c,d$ are the other labels. The coefficients in descending order are

$$
1+ab,\quad \frac{(1+ab)(a+b)}{ab}-F(a,c,d),\quad \frac{1+ab}{ab}.
$$

Each has zero or two positive roots since its leading and constant coefficients are positive and the roots are simple. For fixed $a$, order the three distinct old scores from triples containing $a$. Each of the two larger scores gives two positive roots. Indeed, the corresponding left side $F(a,b,X)$ takes the other two old scores at $X=c,d$, so it takes a value below the target, and it tends to infinity at both ends of the positive axis. Thus at least two of the three quadratics in each group contribute.

The positive-root count is therefore $3+2\sum_a n_a$ with each $n_a\in\{2,3\}$. No roots are counted twice since $G$ is squarefree. The following rational centers give all five possible counts by strict discriminant and coefficient tests.

| Number of edges | Center for the four squared parameters | $n_a$ in the same order |
|---:|---|---|
| 19 | $1/5,1/3,1/2,4$ | $2,2,2,2$ |
| 21 | $1/5,1/4,1/3,2$ | $2,2,2,3$ |
| 23 | $1/5,1/2,3,4$ | $3,3,2,2$ |
| 25 | $1/6,1/5,1/4,2$ | $3,2,3,3$ |
| 27 | $1/5,1/4,1/3,1/2$ | $3,3,3,3$ |

The inequalities persist near these centers. Choose independent values in the neighborhoods to obtain the stated ranks and edge counts. The specific algebraic example in Section 1 is verified separately. It has 23 edges and $E=4$ is one of its possible fifth values. Once $P(2)$ is added to its first eight sites, the only possible tenth is $P(-2)$.

## 6. Reproduction and scope

Use Lean 4.33.1 with Std and Python 3 with python-flint 0.9.0.

```sh
lean -j2 TenSites.lean
python3 -m pip install python-flint==0.9.0
python3 TenSites.py
python3 TenSites.py --second
python3 TenSites.py --example
```

[TenSites.lean](TenSites.lean) checks the area, radius and circle identities, the common-side factor, the five-label coverage argument including its coordinate version, the exact sample tie and the final edge-count arithmetic. The construction by a continuous family, rank recovery, real-root arguments and specialization reasoning are written proofs. The [Python verifier](TenSites.py) performs the rational checks and the finite-field computations, including all 252 five-sets of the exact example via their squared parameters. [TenSites.txt](TenSites.txt) records the three runs.

The rank-four upper bound for general configurations uses the earlier computer-assisted result. The new nonextension calculation concerns four independent opposite pairs on a rectangular hyperbola and the stated exact example. It does not impose that structure on an arbitrary rank-four set.
