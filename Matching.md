# A matching of completion pairs on five sites

Let $S$ be a finite planar set with distinct sites, no three collinear, no four concyclic, and no **rainbow five** (five sites with ten different triangle circumradii). Write $R(uvx)$ for a circumradius. The **shape rank** of a subset is the transcendence degree over $\mathbb Q$ of its coordinates after normalizing two sites to $0,1$ by a direct similarity.

**Theorem.** Suppose $|S|\ge 10$. On any five-site subset of shape rank four, join $x,y$ if for some side $uv$ in the other three sites,

$$
R(uvx)=R(uvy).
$$

This graph is a **matching**. It has at most two edges, and each edge has either one or three witnessing sides. If one edge has three witnessing sides, it is the only edge.

In particular, on eleven sites the earlier [partial-matching restriction](TwoPairs.md#8-a-test-using-just-equal-radii) strengthens to **at most one marked cell per outside site**, with a possible exception for **one full row**. A full column is impossible.

The result uses exact finite-field calculations. The [Lean file](Matching.lean) checks geometric identities, all four weighted graph certificates, and the combinatorial deductions given the geometric reductions. The passage to finite fields and the identification of the graphs are external to Lean. The unrestricted rank-four question at eleven sites remains open.

## 1. The matrix and its four obstructions

Take a quartet $Q$ of shape rank four, called independent, and a fifth site $X$. For distinct $a,b\in Q$ let $\{u,v\}=Q\setminus\{a,b\}$. Mark $(a,b)$ when

$$
R(uvX)=R(uva).
$$

The row specifies the old completion and the column specifies the omitted site. For example, $(0,1)$ for $Q=\{0,1,2,3\}$ means $R(23X)=R(230)$. The quartet has no equal radii. Its normalized four free coordinates are algebraically independent, and the equalities would give nontrivial polynomial relations.

We prove the following bounds whenever there are two marks in **different rows**, after relabeling and allowing the marks to be interchanged.

| Type | Marks | Upper bound on the size of the whole set |
|---|---|---:|
| Reverse | $(0,1),(1,0)$ | Impossible even locally |
| Column | $(0,1),(2,1)$ | 9 |
| Chain | $(0,1),(1,2)$ | 9 |
| Disjoint | $(0,1),(2,3)$ | 7 |

The reverse case equates two old radii on the same side. For the other three cases we calculate possible positions of $X$ and then bound the number of further sites by a compatibility graph. The bounds are upper bounds only. We do not claim examples attaining them.

For $|S|\ge10$ the table leaves only one row. If two cells in that row are marked then all three are marked. Indeed, as proved in [TwoPairs, Section 8](TwoPairs.md#8-a-test-using-just-equal-radii), the three sites of $Q\setminus\{a\}$ have a common projective direction of $(z-a)(z-X)$ in complex notation. General position rules out the degenerate direction locus. Thus $X$ is the opposite of $a$ on the unique rectangular hyperbola through $Q$. On this curve the signed parameters $t$ in $P(t)=(t,1/t)$ can be negated without changing any squared radius in a triangle of distinct sites.

### Why the graph on five sites is a matching

Suppose $X$ has two different partners within a five-set of shape rank four. The two sides are distinct because a side has at most two completions at one radius. The other four sites determine each prescribed radius and side, hence at most two candidate circles for each comparison. The actual two circles through $X$ are distinct. If identical they would contain $X$ and at least three other sites. Their finite intersection makes $X$ algebraic over the other four sites, also after normalizing any pair of those four. Thus those four have shape rank four. The two partners now mark different rows of their matrix, contradicting the table. On five vertices at most two disjoint edges fit.

For two different witnessing sides of the **same** pair $X,a$, the same argument gives an independent quartet after deleting $X$. Two marks in its row give a third. The resulting five sites are $a,-a,b,c,d$ on the chart, with $a,b,c,d$ algebraically independent signed parameters. The [radius formula](TenSites.md#1-construction-and-exact-example) shows that the only repeats are the swaps of $a,-a$ on the three sides of $b,c,d$. Indeed two triples with different multisets of labels have different scores as rational functions. Here their sets of labels already differ, and varying a label appearing on just one side changes that score. This proves the theorem.

### An eleven-site counting consequence

Fix any independent quartet. One exists in a rank-four set by [TwoPairs, Section 1](TwoPairs.md#1-finding-an-independent-quartet). At most one outside site can fill a row by the earlier five-site limit on its hyperbola. Each cell belongs to at most one outside site since the old completion already uses one of the two allowed positions at that radius.

For the seven outside sites, let $e$ count empty matrices, $s$ count full rows, and $d$ count sides of $Q$ for which **both** opposite cells are marked. These two marks necessarily come from different outside sites. The marks number $7-e+2s\le9$. There are only six sides, so

$$
e+d\ \ge\ 1+2s.
$$

In particular, if every outside site marks at least one cell, at least one side is used in both directions. If there is a mate, at least three sides are used in both directions or the deficit must be made up by empty matrices. An empty matrix still allows repeats involving the outside site in both triangles, or two triangles sharing just one vertex. The inequality alone gives no contradiction.

## 2. Constructing the five starting sites

The [independent-quartet argument](TwoPairs.md#2-passing-from-a-quartet-to-a-hyperbola) puts $Q$ on $xy=1$ with four algebraically independent signed parameters. For a mark $(a,b)$ the center of the required circle through $u,v,X$ is $u+v-o$, with $o$ the circumcenter of $uva$. Indeed the two possible centers are reflections across $uv$ and the original circle cannot contain $X$.

For two marks let the reflected centers be $p,q$ and squared radii $r,s$. With $J$ a quarter turn, write $L=|q-p|^2$. The intersections have the form

$$
X=p+t(q-p)+hJ(q-p),\qquad
t=\frac{L+r-s}{2L},\qquad h^2=\frac rL-t^2.
$$

For the column and chain the point 3 is a known intersection, forbidden as $X$. For the disjoint case we keep both roots. In the column case the other intersection is the orthocenter of $023$ by [the reflected-circle argument](TwoPairs.md#8-a-test-using-just-equal-radii). All four triangles on $0,2,3,X$ have equal radius.

Write 4 for $X$ and 5 for a further site $Y$. The following are the exact nontrivial classes of equal radii among the first five sites. Each string denotes one triangle.

| Case | Classes |
|---|---|
| Column | $023=024=034=234$ |
| Chain | $013=034$, $023=234$ |
| Disjoint | $012=014$, $023=234$ |

The stated equalities follow from the marks and the orthocenter property. The absence of other equalities follows from checking all branches in the specialization below.

## 3. From real sites to a finite list

The input to [Matching.py](Matching.py) is

$$
p_0=1{,}000{,}000{,}009,\qquad (t_0,t_1,t_2,t_3)=(1427,31513,13711,414),\qquad (A,B)=(137,173).
$$

As in [SevenExtension, Sections 3–4](SevenExtension.md#3-equations-for-a-single-extension), take $A,B$ algebraically independent over the entire configuration before evaluation. Start with the Gaussian integers with the six independent variables adjoined, localized by inverting all polynomials nonzero in the sample, sending $i$ to a square root of $-1$ modulo $p_0$. All denominators in the center and intersection formulas are units. Adjoin the integral root $h$ and localize again at a maximal ideal over the evaluation ideal. Both reduced roots of the monic quadratic are distinct and split in the prime field. In the two cases with a known root, the other root must reduce to the other image since their difference is a unit. The program runs both disjoint branches. Every triangle of each reduced starting set has nonzero area and numerator, and the program checks exactly the equality classes in Section 2.

### Witnesses and projections

For every repeat-free quartet of the five starting sites, a further site $Y$ must participate in a repeat with that quartet. A witness is a comparison of triangles, supported on the quartets for which it can supply the repeat. Use the signed direction identity for shared sides and cross-multiply squared radii otherwise, as in [SevenExtension](SevenExtension.md#3-equations-for-a-single-extension).

There is one useful simplification when only one triangle moves. For that moving triangle merge tests against equal fixed radii, taking the union of their supports. If a fixed triangle of this radius already contains the two fixed endpoints of the moving triangle, use its stronger shared-side equation. This is necessary even when that fixed completion was outside the particular quartet. If there are already two such completions, the witness is impossible and is discarded.

Use $T=(x+Ay)/(1+By)$ and $V=y/(1+By)$ for $Y=(x,y)$. Homogenize every test and substitute $(T-AV,V,1-BV)$. The bounds on degree are 2 for a common side and 4 or 6 for one or two moving triangles with only a common vertex. At the sample the coefficient of the highest power of $V$ is a nonzero constant in $T$. Normalizing by a nonzero scalar in the calculation preserves roots and gradient independence.

There are no single witnesses covering all the required quartets. Enumerate inclusion-minimal covers by the [earlier recursion](SevenExtension.py), taking pairwise resultants in $V$ within each cover. Remove the projected linear factors at the five starting sites and the two circular points with orders given by the [forced-root table](SevenExtension.md#projection-and-forced-roots). Also count order one at an unused site when substitution gives one of the known base equalities. These are exact monic divisions before evaluation, justified by the Sylvester determinant argument there. The projection of a genuine additional site cannot equal a removed coordinate because $A,B$ are independent.

For each pair whose reduced resultant is nonzero the verifier checks its full product degree before division. Hence the residual leading coefficient is a unit. Recursion prunes when the running residual gcd is a nonzero constant, and checks for a nonzero gcd at every completed cover reached. Consequently every minimal cover has some pair giving a nonzero reduced resultant, even if pruned. A genuine $T$ satisfies that residual equation with unit leading coefficient and is integral. A witness similarly makes $V$ integral. Adjoin all these coordinates together. The [finite-module argument](SevenExtension.md#every-proposed-extra-site-has-a-finite-image) gives a simultaneous reduction to an algebraic closure of the finite field. This also justifies the earlier adjoining of $h$. A genuine cover must survive the gcd test.

For each irreducible factor of each surviving gcd use one root $T$ in its extension field. The program checks that every cover over the root gives the same linear gcd in $V$ and that $1-BV$ is nonzero there. Recover $(x,y)=((T-AV)/(1-BV),V/(1-BV))$. Every conjugate is included as well.

## 4. Bounding the number of sites with the same image

Two witnesses with independent gradients at an image permit at most one characteristic-zero solution over that image satisfying both equations. Indeed, subtract the equations at two proposed solutions. Factoring differences of powers gives two linear equations on the coordinate differences whose coefficient matrix reduces to the gradient matrix. A nonzero reduced determinant is nonzero in characteristic zero.

The program checks such transversality **in every cover**. If the intersection of all covers at the root also contains a transverse pair, give the image capacity one. Otherwise, counting the covers is already an upper bound. The following refinements cover the images with more than two covers.

* **Nonreal points.** In each chain or disjoint run there are two images of the form $(c+d\pm iJ(c-d))/2$ for two fixed sites $c,d$. The scalar $i$ here is a square root of $-1$. These known lifts have zero squared distance to each of $c,d$ and zero direction product for that pair. For every cover a transverse pair of witnesses compares $Ycu$ to $Ydw$ with fixed $u,w$. Both numerators vanish if $u\ne w$, and the direction product gives the necessary equation when $u=w$. Thus the known nonreal lift is forced by subtraction, and we discard the image.
* **Column.** One image is the reduction of the mate of site 1 on the starting hyperbola. This hyperbola contains 4 as the orthocenter of $023$. In every cover at the exceptional image, a transverse pair exchanges completions 1 and 5, so both equations hold identically at that mate by the direction formula. Count this site separately with capacity one. We need no assumption on whether it is compatible with the others.
* **Chain.** There is one image with five covers. All of them impose $015=045$ and a repeat on the quartet $0,1,3,5$. The base equality $013=034$ and the new equality give the same projective direction for $0,3,5$ with completions $1,4$. The degenerate locus would put all three on the perpendicular bisector, impossible. Therefore these sites belong to one rectangular hyperbola determined just by $0,1,4$ and the direction at 0. This can be a different curve from the starting one. Here $1,4$ are opposite. Sites 0 and 3 cannot be opposite, since this would force $014=134$, absent from the base equalities.

  On this second chart write $a,b,c,y$ for the signed parameters of $0,1,3,5$. A repeat on these four requires either a repeated squared parameter or $(abcy)^2=1$ by the [score difference identity](TenSites.md#1-construction-and-exact-example). The former gives only $y=-a,-c$ since both signs of $b$ are already used. The latter requires $abcy=-1$ because signed product $+1$ means concyclicity. Thus this image can account for at most three sites.

In the first two refinements the known point has well-defined projection at the sample since its affine image agrees with the recovered candidate. The remaining images without a common transverse pair are given capacity two, without assuming that two distinct lifts exist.

## 5. Compatibility and the graph certificates

Test each pair of distinct surviving images with every triple of the five starting sites. In each resulting five-set some comparison must pass the squared-radius test by cross multiplication and, for a common side, the signed determinant test as well. The fast rejection in `possible` only discards a pair if some five-set has ten distinct squared radii with nonzero denominators. Otherwise the full tests are applied.

Use Frobenius orbits as vertices. For degrees $j,k$ embed in the field of degree $\operatorname{lcm}(j,k)$ and check the roots form full orbits. Simultaneous Frobenius allows fixing one root of the first factor and using $\gcd(j,k)$ shifts in the second. For the same factor omit shift zero. The code counts ordered pairs with the corresponding orbit lengths and checks the total against the candidate count. Join distinct orbits when any shift passes. Every occupied set of orbits must form a clique, even though pairwise success need not suffice for a real configuration.

Within one orbit fix one occupied image. Every other occupied image of that orbit must correspond to a different passing shift from it. Give the vertex weight equal to its single-image capacity times **one plus the number of passing internal shifts**. For example, in the second disjoint branch only shift 2 passes on the degree-four orbit numbered 40042. This allows two images of that orbit. This refinement avoids counting all four conjugates as mutually compatible.

| Case | Surviving covers | Images counted in graph | Unordered image pairs | Passing pairs | Clique weight bound | Total site bound |
|---|---:|---:|---:|---:|---:|---:|
| Column | 322 | 1,368 | 935,028 | 27 | 3 | $5+1+3=9$ |
| Chain | 680 | 2,565 | 3,288,330 | 76 | 4 | $5+4=9$ |
| Disjoint, first root | 701 | 2,770 | 3,835,065 | 60 | 2 | $5+2=7$ |
| Disjoint, second root | 701 | 2,770 | 3,835,065 | 60 | 2 | $5+2=7$ |

The [output](Matching.txt) lists the graph edges and all weights greater than one. A vertex number is 10,000 times the degree plus the zero-based index of its retained irreducible factor among factors of that degree in lexicographic coefficient order, constant term first. The program finds the weighted bound recursively by selecting one vertex and continuing among its larger neighbors.

[Matching.lean](Matching.lean) checks a second proof of each graph bound. Assign each vertex an interval of consecutive integer colors whose length equals its weight. Unlisted widths are one and unlisted offsets zero. Lean verifies disjoint intervals on every edge and checks that all intervals lie in the stated palette. Distinct slots in a single orbit also have distinct colors. Hence any list of compatible distinct slots injects into the palette. These bounds prove the table in Section 1.

## 6. Reproduction and limits

Use Python 3.10 or later with [SevenExtension.py](SevenExtension.py) and [TwoPairs.py](TwoPairs.py) in the same directory, and Lean 4.33.1 with Std.

```sh
python3 -m pip install python-flint==0.9.0
python3 Matching.py
lean -j2 Matching.lean
```

The Python cases may also be run separately with arguments `0`, `1`, `2`, `3` in that order. One successful prime is sufficient because all possible images of each algebraic branch are checked and the unit and integrality conditions hold.

The rank, reduction and geometric interpretations remain written arguments. The enumeration and construction of the four graphs rely on Python and FLINT. In Lean, `Reduction` and `NeighborhoodTest` state exactly the inputs to the combinatorial implications. The Lean file does not derive these inputs directly from plane geometry.

The next distinction suggested by the counting inequality is between a site with no marks and two different outside sites completing the two fixed radii on the same side. Neither alternative has been ruled out. The simple matching condition on a rank-four five-set also leaves the question of whether **two disjoint completion pairs** can occur there in a large set. Those are different from two disjoint **matrix cells** belonging to one outside site, which have a common completion and were excluded above.
