# Seven sites attain five parameters. Eight force at most four

A **rainbow five** is a set of five points with ten different triangle circumradii. General position means distinct points, no three collinear and no four concyclic. Normalize two labelled sites to $(0,0)$ and $(1,0)$ by an orientation-preserving similarity. The **shape rank** is the transcendence degree over $\mathbb Q$ of the resulting coordinates. Changing the ordered base pair preserves this number since the changes of coordinates are rational and invertible.

**Result.** For finite sets in general position with no rainbow five, the maximum shape rank for seven sites is **five**. For **eight or more** sites the shape rank is **at most four**. Also, a six-site set of shape rank five satisfying the [earlier cyclic equations](FiveParameters.md#6-sharpness-for-six-sites) cannot be extended to seven sites under these conditions.

The lower bound has an elementary construction. The upper bound is a computer-assisted proof using the [previous rank theorem](FiveParameters.md), a specialization argument and the exact calculation in [SevenExtension.py](SevenExtension.py). The [Lean checks](SevenExtension.lean) cover parts of the proof. The full argument has not been formalized in Lean.

For Erdős 827 this cuts the bound from five to four at **every** collision count. At 5,221 collisions the [seven reconstruction entries](SideFactors.md#4-seven-parameters-and-finite-branching) therefore have at least three algebraically dependent entries after taking a maximal independent sublist. Even the five normalized squared radii alone must be algebraically dependent. This does not exclude a 37-site example of lower rank.

## 1. Seven sites by pairwise addition

Pick four points $a,b,c,d$ on a circle. Use their six pairwise sums as sites, and add an arbitrary seventh site subject to general position.

Group the six sums into opposite pairs

$$
(ab,cd),\quad (ac,bd),\quad (ad,bc),
$$

where $ab$ abbreviates $a+b$. The members of each pair sum to $s=a+b+c+d$. Every triple taking one from each pair has the radius of the original circle. Indeed, as edges of a complete graph on four vertices, they are either a star or a triangle. A star such as $ab,ac,ad$ is a translate of $b,c,d$. A triangle such as $ab,ac,bc$ is the image of $c,b,a$ under $x\mapsto a+b+c-x$.

Any four of the six sums have a repeat. If they contain just one whole opposite pair, choose either member of it with the other two sites to get two transversal triples. If they contain two whole pairs, the half-turn $x\mapsto s-x$ exchanges two triangles on one diagonal. Every five of the seven sites contain at least four of the sums.

A general-position example uses $a,b,c,d=(5,0),(4,3),(3,4),(-4,3)$, all of norm five. The seven sites are

$$
(9,3),\ (8,4),\ (1,3),\ (7,7),\ (0,6),\ (-1,7),\ (1,1).
$$

The Lean file checks general position, all 15 core four-sets and all 21 five-sets. The seven-site construction persists on an open neighborhood of these inputs. Vary two center coordinates, one positive radius, four rational parameters on the circle (one per point) and two coordinates of the extra site. For example, parametrize the unit vectors by $((1-u^2)/(1+u^2),2u/(1+u^2))$. The example avoids the omitted direction. The nine scalar inputs can be chosen algebraically independent in this neighborhood.

One recovers $2a=ab+ac-bc$ and similarly the other original points, hence the circumcenter, the radius up to a square root and all four parameters. Thus the raw coordinates have transcendence degree nine. Normalization loses at most four degrees, so the shape rank is at least five. The previous theorem gives equality.

## 2. Two charts suffice for the upper bound

Suppose a set of shape rank five exists with at least eight sites. By applying a similarity with four independent coefficients one obtains a set of raw transcendence degree nine. [Sections 1–4 of the rank theorem](FiveParameters.md#1-choosing-independent-sites) guarantee **five sites already of raw degree nine**. Normalize two of those five. This base has shape rank five. There must be a repeated radius on it. Up to relabelling the two possible supports are

| Case | Base equality | Deletions to test for a new site |
|---|---|---|
| 4 | $R(012)=R(013)$ | $0,1,2,3$ |
| 5 | $R(012)=R(034)$ | $0,1,2,3,4$ |

Here $012$ denotes a triangle on the indexed sites. Set $p_0=(0,0)$ and $p_1=(1,0)$. Write $o=(1/2,h)$ for the center of $012$. On a circle through the origin with center $q$ the second point in direction $(1,u)$ is

$$
L(q,u)=\frac{2(q_x+u q_y)}{1+u^2}(1,u).
$$

In both cases $p_2=L(o,c)$.

* In case 4 the other center is $(1/2,-h)$ by general position and the perpendicular bisector property. Use $p_3=L((1/2,-h),d)$ and $p_4=(e_x,e_y)$. The five parameters are $h,c,d,e_x,e_y$.
* In case 5 the center $q$ of $034$ has the same norm as $o$. Rotate $o$ by the rotation with cosine $(1-z^2)/(1+z^2)$ and sine $2z/(1+z^2)$ to obtain $q$. Use $p_3=L(q,u_1)$ and $p_4=L(q,u_2)$. The parameters are $h,c,z,u_1,u_2$.

These charts cover every base of the specified rank. A vertical line in the circle parametrization gives $(0,2q_y)$ with no direction parameter, and the omitted rotation gives $q=-o$ with no rotation parameter. Either exception leaves at most four parameters. For the same reason the five parameters actually used must be algebraically independent. Thus any rational identity at the base holds identically in its chart.

The program evaluates both charts in a finite field and checks that the listed equality is the **only** repeated pair among the ten base triangles. All denominators there are nonzero. Any additional equality at rank five would be a rational identity and would also hold in this evaluation. Thus, for each deletion in the table, a repeat in the remaining four sites and a new site must involve the new site. Case 4 needs no test for deleting site 4 since the base equality survives.

## 3. Equations for a single extension

Write $Y$ for a new site, indexed by 5. A witness is a pair of different triangles involving $Y$ in their union. It covers those deletions in the table for which neither triangle uses the deleted site. Ignore witnesses covering no deletion. In case 4 omit the two witnesses equating $R(015)$ to $R(012)$ or $R(013)$. Through $01$ there are at most two circles of this radius and both already contain a third site.

For a shared side $xy$ with completions $p,q$, use the necessary equation

$$
[(x-p)(x-q),(y-p)(y-q)]=0,
$$

using complex multiplication and the real two-dimensional determinant. See the [signed cotangent argument](FiveParameters.md#when-neither-triangle-has-a-private-mobile-site). For triangles sharing just one vertex cross multiply the formula

$$
R(abc)^2=\frac{|a-b|^2|b-c|^2|c-a|^2}{4[b-a,c-a]^2}.
$$

The resulting degrees in $Y$ are at most 2 for a shared side, 4 for one moving triangle in the second test, and 6 for two moving triangles in that test. The sample checks these degrees. For each new site in a genuine configuration choose an inclusion-minimal cover of the required deletions by its witnesses. The code only needs to consider incomparable deletion sets within a cover. It recurses by covering the first uncovered deletion, discarding a prefix as soon as one of its members is redundant. Each minimal cover can be reached this way.

### Projection and forced roots

Introduce independent projection parameters $A,B$ over the whole configuration and let

$$
t=\frac{x+Ay}{1+By},\qquad v=\frac{y}{1+By}.
$$

Homogenize each witness polynomial at its indicated degree and substitute $(t-Av,v,1-Bv)$. This gives a polynomial in $t,v$. The coefficient of the highest power of $v$ is a nonzero constant in $t$ at the sample. In particular the degree in $v$ is unchanged. For each pair of witnesses in a cover form their resultant in $v$.

Before taking gcds, remove forced factors at the five base sites and the two circular points at infinity $(1,\pm i,0)$. Their projected coordinates are distinct at the sample. At infinity they are $(1\pm Ai)/(\pm Bi)$. The following lower bounds on orders of vanishing of one witness suffice.

| Witness | Finite base sites with forced vanishing | Order at each circular point |
|---|---|---|
| $Y$ is a shared endpoint | 1 at each of the three fixed sites involved | 0 |
| $Y$ is a completion of a shared side | 1 at each endpoint of that side | 1 |
| One common vertex | 2 at each fixed site in a triangle containing $Y$ | 2 |

In addition, a base site outside the support has order at least 1 if substituting it for $Y$ gives exactly the base equality. The endpoint orders follow by substitution. For a variable completion the quadratic part is a multiple of $x^2+y^2$ by the cotangent identity. For a triangle containing $Y$, both numerator and denominator of the squared radius vanish to order at least two at either fixed vertex. At a circular point both moving distance factors vanish, and in the degree-four case the lower-degree term acquires the square of the homogenizing coordinate.

If the orders at the same point are at least $r,s$, remove $(t-t_0)^{rs}$ from the resultant. Here is a direct justification. Translate the point to the origin and use ascending powers of $v$ for the Sylvester matrix. A row for $v^j f$ has entry in column $l$ divisible by $t^{\max(0,r+j-l)}$, and similarly for $g$ with $s$. For the first $r+s$ columns the row weights $r+j,s+j$ used by any determinant term sum to at least the sum of the $s$ weights $r,\ldots,r+s-1$ and the $r$ weights $s,\ldots,s+r-1$. Subtracting the column indices $0,\ldots,r+s-1$ leaves $rs$. This proves divisibility, including for nontransverse intersections.

The projection parameters are independent, so the projected coordinate of an actual new site differs from every removed coordinate. Indeed coincidence as an identity in $A,B$ forces equality of the projective points. Thus every **residual** resultant still vanishes at its $t$. Removing these roots only after numerical specialization would require extra care. Here the divisibility holds over the chart before specialization.

## 4. Why finite specialization is conclusive here

This step must address both escape to infinity and collision of previously distinct sites. A search over the rational points of a finite field alone would not give the conclusion.

Use the first sample in [SevenExtension.py](SevenExtension.py), with prime $p=1{,}000{,}000{,}009$ and $(A,B)=(137,173)$.

| Case | Parameter values in the order of Section 2 |
|---|---|
| 4 | $56113,7773,663,3371,7892$ |
| 5 | $56113,7773,17371,6211,73111$ |

Let $R$ be the ring obtained from the Gaussian integers with the seven independent variables (five chart parameters and $A,B$) adjoined, by inverting all polynomials that evaluate to nonzero elements at the sample. Send $i$ to a square root of $-1$ in the prime field. The independent variables identify this ring with a subring of $\mathbb C$. The evaluation map onto $\mathbb F_p$ has kernel $\mathfrak m$ and elements outside the kernel are units. All witness coefficients and forced projection coordinates belong to this ring. Dividing by the monic forced factors commutes with reduction because the division is exact before reduction.

### Every proposed extra site has a finite image

For degrees $d,e$ the resultant in $v$ has $t$-degree at most $de$. For example, each coefficient of $v^j$ in the first polynomial has degree at most $d-j$ in $t$, and the Sylvester determinant terms have total selected coefficient index $de$ by the row shifts. The program checks that **every nonzero specialized resultant has degree exactly $de$** before the forced divisions. Its residual therefore has unit leading coefficient in $R$.

The code discards a cover prefix only if its residual resultants already have constant nonzero gcd after reduction, or by the combinatorial redundancy rule. A zero resultant adds no restriction. At every complete cover that the code reaches, the gcd is checked to be nonzero. Thus each minimal cover, including one pruned by the gcd test, has some nonzero specialized resultant. For an actual point the corresponding residual cannot be a nonzero constant before reduction, since it vanishes there. Dividing by its unit leading coefficient makes it monic. This proves that $t$ is integral over $R$. Any witness equation with unit leading coefficient in $v$ now makes $v$ integral as well.

Adjoin the $t,v$ of all proposed extra sites to $R$ to get a finite $R$-module $S$, using their monic equations. The evaluation extends simultaneously to a homomorphism from $S$ into an algebraic closure of $\mathbb F_p$. Indeed, if $\mathfrak m S=S$, express a finite list of module generators in terms of itself using a matrix with entries in $\mathfrak m$. Subtract that matrix from the identity. Its determinant is a unit annihilating the generators, which is impossible. Hence $S/\mathfrak m S$ is a nonzero finite-dimensional algebra over the prime field. Quotient by a maximal ideal to obtain a finite extension field.

Consequently any actual cover survives the gcd test. This order of argument also justifies pruning before completing the enumeration. We have used a **single** reduction for all sites, so equations between sites are preserved.

### Images are determined by the projected roots

For each surviving minimal cover factor its residual gcd over the prime field. For each distinct irreducible factor take $t$ to be a root in the corresponding finite extension field. The code checks that the gcd in $v$ of the actual witness equations of each cover above this root is linear, and that all such covers give the same monic linear polynomial. This determines one $v$. It checks $1-Bv\ne0$, so affine coordinates are recovered as

$$
(x,y)=\left(\frac{t-Av}{1-Bv},\frac{v}{1-Bv}\right).
$$

All conjugates satisfy the same conclusions. We keep all roots, including ones defined only over extension fields.

### Distinct sites cannot reduce to the same candidate

At each candidate retained, the code finds two witness polynomials common to **every** surviving cover at that root whose gradients in $t,v$ have nonzero determinant there. Suppose two sites have that image. Subtract their two equations in characteristic zero. Each difference has the form

$$
f(t_1,v_1)-f(t_2,v_2)=a_f(t_1-t_2)+b_f(v_1-v_2).
$$

Here $a_f,b_f$ belong to $S$, by first changing $t$ and then $v$ and factoring each difference of powers. Their images at coinciding arguments are exactly the two partial derivatives. Thus the determinant of the two rows is nonzero already in characteristic zero. The two sites coincide, contrary to general position.

There is one special root in case 5, with image $o+q$. In characteristic zero this point lies on both original circles, since its differences from their centers are $q$ and $o$ and the norms agree. It is forbidden by general position. For each cover above this root the code checks that **within that cover** a transverse pair of witnesses compares triangles from opposite circles. More precisely one triangle uses indices in $\{0,1,2,5\}$ and the other in $\{0,3,4,5\}$, in either order. These equations vanish identically at the characteristic-zero point $Y=o+q$. In the shared-side case the common side is $0Y$ and the two circles are distinct, giving the signed determinant identity. The charts are generic, so $o+q$ is a distinct second intersection and projection has nonzero denominator. Applying the same difference argument against this known point forces equality to it in characteristic zero. We may therefore remove this root.

## 5. The compatibility calculation

Form a graph on the resulting candidates over the algebraic closure. For two distinct candidates and **each of the ten** triples of base sites, some pair of triangles among the resulting five sites must have equal squared radius after cross multiplication. If the pair shares a side, require the signed determinant equation too. No division by a specialized area is used. Even if extra degeneracies occur, every genuine pair must pass these necessary tests. Join the two candidates if they pass all ten tests.

The graph computation enumerates roots by Frobenius orbits. For two irreducibles of degrees $a,b$ use the field of degree $\operatorname{lcm}(a,b)$, checking that the roots form full orbits there. Fix one root of the first polynomial. Simultaneous Frobenius reduces the relative shifts of the second orbit to $0,\ldots,\gcd(a,b)-1$, since shifts differ by multiples of $a$ modulo $b$. For the same orbit omit shift zero. The code checks that the resulting counts account for every ordered pair of distinct candidates.

| First sample | Case 4 | Case 5 |
|---|---:|---:|
| Witness equations | 118 | 135 |
| Incomparable witness pairs | 4,537 | 6,570 |
| Minimal covers left by the gcd test | 153 | 77 |
| Distinct projected roots | 483 | 99 |
| Candidates after the forbidden intersection test | 483 | 98 |
| Unordered pairs | 116,403 | 4,753 |
| Compatible pairs | 29 | 5 |
| Triangles | **0** | **0** |

For the final triangle test, collapse roots of the same irreducible into one vertex, keeping an edge if any pair passed. The program checks that a loop occurs only at a degree-two orbit with no other neighbor, and that no three distinct orbit vertices are pairwise adjacent. This also excludes triangles before collapsing. The first run's orbit graphs are explicitly listed in the [output](SevenExtension.txt) and checked for bipartiteness in Lean after splitting the single isolated two-root loop.

An eight-site realization of shape rank five would give **three distinct pairwise adjacent candidates** in one of these graphs. This contradiction proves the four-parameter bound. The same proof applies to larger sets by keeping the five-site base and any three extra sites. The [semialgebraic dimension argument](FiveParameters.md#4-normalization-and-parameters) also gives dimension at most four for each fixed size of at least eight.

### The earlier cyclic family

Suppose six sites of shape rank five satisfy the three cyclic equations on pairs $P,Q,R$, comparing the triangles on side $P$ completed by $Q$, then on $Q$ completed by $R$, then on $R$ completed by $P$. Choose the rank-five base **inside these six sites**, using the previous rank theorem. An extension to seven would give an edge above this base. For each compatible edge the program checks both choices of one endpoint to go with the base, and all 30 directed cycles (five choices for the pair containing site 0 and six for the next pair). None satisfies all three shared-side equations. These equations would be preserved by reduction, so such an extension is impossible at rank five. The seven-site construction in Section 1 uses a different pattern.

## 6. Reproduction and limits

Run with Python 3, python-flint 0.9.0, and Lean 4.33.1 with Std.

```sh
python3 -m pip install python-flint==0.9.0
python3 SevenExtension.py
python3 SevenExtension.py --second
lean -j2 SevenExtension.lean
```

The second run changes the prime to $998{,}244{,}353$, the projection and both sets of chart parameters. The factorizations differ, while both candidate counts, both edge counts, the triangle exclusion and the cyclic exclusion agree. One successful specialization suffices for the proof. [SevenExtension.txt](SevenExtension.txt) records both runs.

[SevenExtension.lean](SevenExtension.lean) checks the pair-sum geometry identities, the exact seven-site example, the linear uniqueness step, and the final finite graph certificates for the first run. The rank arguments, specialization proof and interpretation of the polynomial computations are written mathematics. The enumeration, resultants, finite fields and matching of the orbit graphs to those computations rely on the Python verifier and FLINT. No conclusion here rules out configurations of shape rank four or less at 37 sites.
