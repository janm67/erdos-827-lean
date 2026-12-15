# The simultaneous polynomial test and reconstruction from four sites

Take 37 distinct planar sites with no three collinear and no four concyclic. Write a radius by its **square** $s$ unless otherwise stated. The [five-radius theorem](FiveRadii.md) gives the following necessary condition for a counterexample at 5,221 collisions. There are five distinct squared radii $s_1,\ldots,s_5$ at which every pair has a completion. At each radius 660 pairs have two completions and six pairs have just one. At least seven sites are full at all five radii. A full site has two completions on every incident pair.

This note proves three consequences.

1. One quintic divides all 666 side products. Its square divides at least 636 of them.
2. The earlier square test at a site has an exact interpretation, including multiplicity. In the reciprocal-radius variable the five radii give a common factor of degree **20**. A possible simple-root exception can be identified and removed.
3. Up to similarity, configurations satisfying the condition have at most **seven real parameters**. There is a choice of four initial sites from which all 33 others can be reconstructed with finite branching once the five radii and triangle incidences are given.

The third result uses the incidence pattern behind the first. None of these conclusions excludes all such configurations.

## 1. A quintic common to every side

For a pair $a,b$ let $\rho_{abc}$ denote the squared circumradius and put

$$
F_{ab}(s)=\prod_{c\ne a,b}(s-\rho_{abc}),\qquad H(s)=\prod_{i=1}^5(s-s_i).
$$

Each side has exactly 35 factors. Since the five roots are distinct and each occurs at least once, $H$ divides every $F_{ab}$. Only the union of the five sets of single sides can miss the second copy of any factor. This union has size at most 30, so $H^2$ divides at least 636 of the $F_{ab}$. All 36 sides through each common full site belong to this latter family.

[SideFactors.lean](SideFactors.lean) proves this directly from the earlier endpoint hypotheses. The proof of `Config.quinticEndpoint` represents products as lists of linear factors and proves the corresponding multiset permutations and evaluation identities, with quotients of lengths 30 and 25. The count 1,272 is for ordered sides. Reversing a side preserves the multiplicities.

For a proposed point set there is no need to guess the quintic. Compute the monic gcd of all side products. Its roots are exactly the squared radii present on every side. For each distinct root count the sides where the derivative is nonzero and test the endpoint conditions. At any one site $p$ define the monic polynomial

$$
G_p=\gcd_{q\ne p}\big(F_{pq},F'_{pq}\big).
$$

A side has at most two completions at any given radius by general position. Thus $G_p$ is squarefree and its roots are precisely the squared radii at which $p$ is full.

## 2. What the square test detects

Translate $p$ to the complex origin. Let $w$ run over the $n=36$ other nonzero site vectors and put

$$
u_w=w/\bar w,\qquad f_w(z,s)=z^2-wz+s u_w,\qquad P(z,s)=\prod_w f_w(z,s).
$$

Here $z$ is a center displacement in physical coordinates. For $s=R^2>0$ the two centers through $0,w$, when they exist, satisfy $z\bar z=s$ and $\bar w z+w\bar z=|w|^2$. Eliminating $\bar z$ gives $f_w=0$.

Match the top $n+1$ coefficients of $P$ by the square of a monic polynomial $B(z,s)$ of degree $n$ in $z$. This determines $B$ uniquely over $\mathbb C[s]$, since each new coefficient is obtained by subtracting known terms and dividing by two. Set

$$
D=P-B^2,\qquad \deg_z D<n,\qquad
\Delta_p(s)=\gcd_{0\le j<n}[z^j]D(z,s).
$$

Use a monic gcd. It is well defined since $P(z,0)=z^n\prod_w(z-w)$ has simple nonzero roots.

**Exact identity.** With $M_p=\max_w |w|^2/4$,

$$
\boxed{\Delta_p=G_p^2\,T_p,\qquad T_p\in\{1,s-M_p\}.}
$$

The second choice occurs precisely when at $M_p$ all farthest spokes are tangent with zero completions and every other spoke has two completions. In particular a genuine full root has order exactly two in the gcd. This means every residual coefficient has order at least two and at least one has order exactly two.

### Classifying the roots, including complex candidates

A common zero $s_0$ of the residual coefficients is equivalent to $P(z,s_0)$ being a square. We have excluded $s_0=0$. No root $z$ can now be zero. If two different factors vanish there, let $v=s_0/z$. For their two site vectors $w,x$ we have

$$
\bar w z+w v=|w|^2,\qquad \bar x z+x v=|x|^2.
$$

The determinant is nonzero since $0,w,x$ are noncollinear. Conjugation followed by exchanging the two unknowns preserves this system. Uniqueness gives $v=\bar z$ and $s_0=|z|^2>0$. No third factor vanishes there, by the prohibition on four concyclic sites.

A double root within $f_w$ occurs only at $s_0=|w|^2/4$, with $z=w/2$. Such a tangent root cannot also occur in another factor of a square, since its total multiplicity would then be three. Thus for a square every root is either a simple root shared by precisely two factors, or a lone tangent double root. All nontangent spokes have two genuine completions. A tangent spoke has none. Every spoke has $|w|^2\le4s_0$, so a tangent exception must occur at $M_p$. Conversely these descriptions give squares directly.

### Exact orders of vanishing

At a full radius $s_0$, $B(z,s_0)$ has $n$ distinct roots. At each such root two factors of $P$ vanish, so $P_s$ vanishes as well. Hence $D_s=P_s-2BB_s$ vanishes at those same $n$ points. Its degree in $z$ is less than $n$, so $D_s(z,s_0)$ vanishes identically.

To see why the order cannot reach three, fix one root $z_0$ belonging to factors $w,x$. Their linear parts in $h=z-z_0$ and $k=s-s_0$ are

$$
(2z_0-w)h+u_w k,\qquad (2z_0-x)h+u_x k.
$$

Their determinant times $z_0$ equals $z_0^2(u_x-u_w)$ by the two root equations, and is nonzero by noncollinearity. The quadratic part of $P$ is therefore a nonzero multiple of the product of two independent linear forms. It cannot be the square of the linear part of $B$. If $(s-s_0)^3$ divided every coefficient of $D$, those quadratic parts would agree. This proves exact order two.

At a lone tangent root, $P_s$ is $u_w$ times a product of nonzero factors, and $B=0$. Thus $D_s$ is nonzero there and the exceptional root has order one. This completes the proof.

### Translation to the earlier variable

With $t=1/R$ the polynomial in [FiveRadii.md](FiveRadii.md) equals $t^{2n}P(z/t,t^{-2})$. Matching its monic square commutes with the same scaling. Each nonzero root $s_i$ has two inverse images $t=\pm1/\sqrt{s_i}$ and the change of variable preserves their orders. For the seven common sites, **every** residual coefficient in the earlier variable is divisible by

$$
\prod_{i=1}^5(1-s_i t^2)^2.
$$

This doubles the previously established degree-ten condition. It also shows that after discarding the possible tangent factor the square test encodes exactly the same full radii as the side gcd. A second independent obstruction must use additional information, such as the relations among the triangle incidences.

## 3. Reconstruction from four sites

Call a triple **selected** if its squared radius is one of the five. On each pair $a,b$ let $N(a,b)$ be the set of third sites of selected triples. It has size ten minus the number of the five radii where that pair is single. The ten potential completions are distinct because a triangle has only one circumradius. Across all pairs there are 30 missing completions. At each site there are at most ten missing completions, since each single-side graph has degree zero or two. In particular $|N(a,b)|=10$ whenever $a$ is common full, meaning full at all five radii.

Starting with a set of known sites, repeatedly add any outside site that forms selected triples with **two distinct unordered pairs** of known sites. The pairs may share a vertex. Call a set closed if no addition is possible. Intersections of closed sets are closed. The final set reached by this process is independent of order, since every closed superset contains every successive addition.

**Reconstruction theorem.** For at least four of the common full sites $a$ there exist $b$ and distinct $c,d\in N(a,b)$ for which starting from $a,b,c,d$ reaches all 37 sites.

The proof below uses only the incidence conditions. The numerical implications are separately checked in [Reconstruction.lean](Reconstruction.lean).

### Bounds on closed sets

Let $S$ be a proper closed set of size $m\ge4$. Let $l$ be the sum of missing completions on its internal pairs across the five radii. Summing $|N|$ over those pairs counts an internal selected triple three times. All outside sites together contribute at most $37-m$, by closedness. Thus

$$
10\binom m2-l\le 3\binom m3+37-m,\qquad l\le30.
$$

For any $x$ outside $S$, sum $|N(x,y)|$ over $y\in S$. At most ten completions are missing at $x$. At most one selected triple uses $x$ and two sites of $S$, contributing twice. Each other outside site can contribute at most ten, giving

$$10m-10\le 2+10(36-m).$$

These bounds leave only $m=4$ or $11\le m\le18$. For $m=4$ we need $l\ge15$. Each of the five single-side graphs is a six-cycle or two triangles. Either induces at most three edges on any four sites. Therefore a closed four-set has exactly three single edges at **each** radius, touching at least three nonfull sites at that radius. In particular if a common full $a$ belongs to the four-set, its other three vertices form a triangle of single sides at each radius.

Call proper closed sets of size 11 through 18 large. Two distinct large sets meet in at most four sites. To see this, let $C$ be their intersection of size $k$, and take a large set $S$ of size $m$ among the two with $x\in S\setminus C$. Sum $|N(x,y)|$ over $y\in C$. Closedness of $C$ bounds contributions from $C$ by two. Each other site of $S\setminus C$ contributes at most ten. Each site outside $S$ contributes at most one by closedness of $S$. Hence

$$10k-10\le 2+10(m-k-1)+37-m.$$

With $m\le18$ this excludes $k\ge11$. Since $C$ is closed, $k\le4$.

### What follows if all starts at a fail

Fix a common full $a$ and assume every start of the specified form at $a$ stops in a proper closed set. For **each** $b\ne a$ we first show that one large set $S_b$ contains $\{a,b\}\cup N(a,b)$.

Fix the first of the five radii. If $b$ has two single neighbors there, take one of them as $x$. Otherwise choose any $x\notin\{a,b\}$. Every closed four-set containing $a,b$ must contain $x$, by the four-set observation. Put $U=N(a,b)\setminus\{x\}$, of size nine or ten. For every pair $c,d$ in $U$, the closure of $a,b,c,d$ is proper by hypothesis. It cannot have size four since the starting set omits $x$. Thus it is large.

Take the distinct large sets so obtained. Delete $a,b,x$ from each. The resulting sets have size at least eight in a universe of size 34. Any two intersect in at most one point. Indeed the original intersection is closed, contains $a,b$ and has size at most four, with equality forcing $x$ to belong to it. There are at most six such sets, since seven would have union of size at least $7\cdot8-\binom72=35$.

Intersect the resulting sets with $U$. These blocks cover every pair of $U$, and distinct blocks meet in at most one point. One block must cover all of $U$. Otherwise let the largest block have size $k$. One outside point needs $k$ other blocks to join it to this block, so $k\le5$. There are now at least two outside points. Their two lists of $k$ blocks can share at most one block, so $2k-1\le5$. This gives $k\le3$, too small for six blocks to cover even the 36 pairs on nine points.

Repeat with the other single neighbor of $b$, or any different admissible $x$ if $b$ has none. The two large sets found both contain $a,b$ and at least eight common neighbors, so they coincide. Their union contains all ten neighbors. This proves existence and uniqueness of $S_b$.

### Three groups for any failing anchor

On the other 36 sites draw the graph in which $b,c$ are adjacent if $abc$ is selected. It is a simple 10-regular graph. All neighbors of $b$ lie in $S_b$. Group vertices by the set $S_b$ assigned to them.

For one assigned set $S$, put $A=S\setminus\{a\}$. We have $11\le |A|\le17$. Every vertex outside $A$ has at most one neighbor inside it by closedness of $S$. Thus there are at most $36-|A|$ edges leaving $A$. If $b\in A$ is assigned another set, it has at most two neighbors in $A$, since both $a,b$ already belong to the intersection of two distinct large sets. Each such vertex uses at least eight edges leaving $A$. There are at most three of them, so the group assigned $S$ has size at least eight. This gives at most four groups.

An edge between two different groups has both endpoints in the intersection of their assigned sets. Besides $a$ that intersection contains at most three sites. A simple bipartite graph on at most three vertices has at most two edges, so a group has at most six edges to all other groups combined. A group of size $k$ must send at least $k(11-k)$ edges out by degree ten. This excludes sizes 8, 9 and 10. Consequently the 36 vertices split into exactly three groups of sizes 11 through 17. Their three assigned large sets cover all 37 sites, each has size at least 12, and each contains $a$.

### Comparing anchors

Any two failing common full anchors give the same three large sets. Otherwise a new set of size at least 12 from one family meets each of the three covering sets of the other family in at most four sites. Equality is necessary throughout. These three intersections must be disjoint closed four-sets, each using at least three nonfull sites at the first radius. There are only six nonfull sites there.

All failing anchors therefore belong to each of the same three sets. Any two of the sets meet in at most four sites. A closed intersection of size four cannot consist of four common full sites. Thus at most three common full anchors fail. At least seven are available, proving the theorem.

## 4. Seven parameters and finite branching

Choose a successful start and normalize $a=(0,0), b=(1,0)$ by a similarity. Use the five normalized squared radii and the first coordinates of $c,d$ as parameters. For fixed discrete choices of the two triangle labels, each of $c,d$ lies on one of at most two prescribed-radius circles through $a,b$. Fixing the first coordinate therefore leaves at most four positions each.

At each subsequent step the two known pairs and radii offer at most two circles per pair. The two circles used in a valid realization cannot coincide. Their two different known pairs contain at least three known points, and the new point would be a fourth concyclic site. Each choice gives at most two intersections, hence at most eight positions per step.

For a fixed choice of labels, order and witnessing pairs this gives at most $4^2\,8^{33}=2^{103}$ branches for fixed parameter values. The discrete choices are finite. More precisely all normalized coordinates can be obtained from the seven parameters by field operations and at most 103 successive square-root adjunctions. The initial two sites beyond the base use at most two each. A subsequent site uses at most two for the centers and one for the intersection. This gives a dimension upper bound of seven for the semialgebraic family up to similarity, with no assertion that the bound is attained.

### Checks and limits

[SideFactors.py](SideFactors.py) contains exact side and center polynomial calculations for rational input. It also finds successful starts for a chosen set of squared radii and checks the geometric branches of a given reconstruction. The tests include an orthocentric four-site system, a genuine tangent exception, the earlier [six-site example](FiveRadii.md), and a 37-site negative control on a parabola. The six-site test starts with 0,3,1,2, then recovers 4 from pairs 12 and 13, and 5 from pairs 23 and 24. It uses radius 65. The known coordinates select a branch after each step. This is a test of the method, with no 37-site realization claimed.

The center calculation uses exact subresultants. A degree-preserving reduction modulo 65,537 with $i$ sent to 256 sometimes certifies coprimality early. Coprimality there makes the original resultant nonzero. No inference of a common factor is made from a modular coincidence.

Use Lean 4.33.1 with Std and Python 3 with SymPy 1.14.0. Follow the [build instructions through Peak31](FiveRadii.md#reproducing-the-checks), producing `Peak31.olean`, then run

```
export LEAN_PATH=.
lean -o FiveRadii.olean FiveRadii.lean
lean SideFactors.lean
lean Reconstruction.lean
python3 -I SideFactors.py
```

`Config.quinticEndpoint` is a Lean deduction in the labeled model from the 31-full-site cap and the counterexample and collision hypotheses. The geometric cap has the earlier [written proof with arithmetic checks](CoreMoments.md). [Reconstruction.lean](Reconstruction.lean) checks the linear-form determinant, the quadratic obstruction, the scalar counting steps and the quadratic root bound. The polynomial gcd argument, combinatorial assembly, geometric reconstruction and dimension bound are written proofs. Excluding the remaining parameter choices is open.

