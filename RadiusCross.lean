import Std
/-!
# Erdős 827 • two external sites

Standalone Lean 4.33.1 with Std. Run lean -j2 RadiusCross.lean.
The new section Sites827.Rect.Cross is at the end.

Fix a,b,c in an independent 18-set of a counterexample. Compare the
three triangle radii at x with those at y, using different rows among
ab, ac, bc. For distinct outsiders there are six such comparisons.
Cross.crossCap bounds their sum by one via Rigid.uniqueCollision.
The matrix is symmetric with zero diagonal (symmVisible and diagonal).

On the 15 outsiders each ordered pair of rows has 14 common colors.
Each row omits the common face color and its own distinct edge color.
Consequently fortyTwo counts 84 ordered matches, or 42 unordered ones.

Remove x from those 15 sites, leaving 14 outside U={a,b,c,x}.
For each of the six comparisons the row at y supplies the required
color exactly once unless that color is omitted on its edge. The
deficits count charges on U with neither endpoint x. Theorem degreeEq
uses splitBlock and centerRow to express the degree of x as
  9 + wt(blocked x) - blockedCount U - centered x.
Theorem faceScore subtracts this degree from 42. It identifies twice
the resulting score with the full ordered sum on the remaining 14.

Theorem total364 adds the scores for all four omitted vertices.
Among 4 * choose(14,2) = 364 tests, exactly 144 + 2 * blockedCount U
have a visible equality. No matching model or binary hypothesis is
used. This count does not determine the locations of the matches.
The companion CrossRows.lean proves a finite obstruction with two
particular rows fixed in the separate round-robin model.
-/
/-!
# Erdős 827 • coupling the four faces

Standalone Lean 4.33.1 with Std. Run lean RadiusCoupling.lean.
The new section Sites827.Rect.Coupling is at the end.

For d in a four-set U, count incoming replacements into U minus d
whose source lies outside all four sites. This is flow S xs U d.
The three rows of each face contribute to the count as in Glue.balance.
The four faces together involve six rows, each in two equations.

Theorem faceLink identifies this number with the number of external
extensions having collision center d. Indeed both counts become three
when we add back all charges from d on U. This is equality of counts,
without an assertion that the same external sites contribute.

Theorem fourFaces gives total outside flow 12 minus the blocked count.
Under the binary hypothesis, profile gives only 2 or 3 for each face.
Consequently a zero block has profile (3,3,3,3), and a block of weight
one has profile (2,3,3,3) up to order. The latter deficit is opposite
the source of its charge. These statements require no prescribed
matching family. FourRows.lean separately tests the round-robin model.
-/
/-!
# Erdős 827 • compatibility across the three rows of a triangle

Standalone Lean 4.33.1 with Std. Run lean RadiusGlue.lean.
The new section Sites827.Rect.Glue is at the end.

In an independent 18-set of a counterexample, a row ab at input x
encodes the squared radius of abx. Its step endpoint is the vertex
paired with a in the matching omitted at that color. Theorems decode
and agree recover a single color from the three cyclic step endpoints.

Fix abc. For x outside abc count a contribution to k_ab(c) when the
matching at color abx pairs x with c. Theorem balance gives

  k_ab(c) + k_ac(b) + k_bc(a) = 3.

This follows from Transfer.incomingThree by identifying each face
and reindexing. It holds even with multiple blocked targets. In
particular any two rows sharing a site have a combined budget of three
at their opposite inputs. PairConflict.lean illustrates this restriction
in a separate model. The law uses the counterexample hypotheses and is
not asserted for arbitrary symmetric colorings.

For the binary case, consider the larger support of all inputs x at
which the color of abx pairs ANY of a,b,x with c. Theorem separated_iff
says the binary condition is equivalent to disjointness of these
supports for the rows ab and ac at every ordered triple abc.
No cyclic symmetry or particular family of matchings is required.
Existence of a globally consistent binary solution remains open.
-/
/-!
# Erdős 827 • a pair criterion for binary blocked counts

Standalone Lean 4.33.1 with Std. Run lean RadiusBinary.lean.
The new section Sites827.Rect.Binary is at the end.

In an independent 18-set X in a counterexample, fix ordered anchors a,b.
For each remaining c, mark arrows from c to the three partners of a,b,c
in the matching omitted at radius abc. The arrow for a is called step.
This is a fixed-point-free permutation on the 16 remaining sites, by
permutation. Reversing the anchors gives the corresponding one for b.

Test asks that no step c → d has any arrow d → c at the same anchors.
Theorem criterion proves equivalence to every four-set having blocked
count at most one. Indeed, two blocked targets c,d on the same four-set
give opposite arrows over its other pair. If both arrows use the moving
site, they violate Transfer.noReverse. Otherwise we can order the anchors
to make one arrow a step. No cyclic hypothesis is used.

Theorem zeros gives exactly three zero extensions at each triple when
the tests pass. Thus the zero blocks through any pair give a cubic graph.
This reduction leaves simultaneous feasibility of the tests open.
-/
/-!
# Erdős 827 • directed replacements in an independent 18-set

Standalone Lean 4.33.1 with Std. Run lean RadiusDesign.lean.
The new section is Sites827.Rect.Transfer at the end. Earlier headers
describe previous results. The new proofs do not need an ordering of K.

Given an independent 18-set X in a counterexample, take a triple T and
a vertex x of T. In the perfect matching missing at the radius of T, let
d be the partner of x. It lies outside T. Replace x by d. For the union
U of the two triples, charge S X U x d records this directed replacement.

* outgoingThree and incomingThree give three outgoing and three incoming
  replacements per triple. The latter follows from the 42 centered
  extensions through a fixed triple and 15*3 - 42 = 3.
* noReverse excludes a replacement back along the same edge. Such a
  reversal would give both triples the unique missing radius for xd,
  contradicting independence because they share their other two sites.
* pairEight identifies the unique missing color for each ordered pair
  x,d and counts the eight possible unordered pairs b,c in triangles
  xbc at this color. Each gives a replacement x → d. Conversely every
  such replacement uses that color by Leave.omittedColor. Thus the
  816 triples account for 2448 directed replacements, also 18*17*8.

These are constraints on actual blocked assignments. The separate
RoundDesign.lean studies an abstract weight model with no geometry.
It does not supply a configuration or prove the 18-site case impossible.
-/
/-!
# Erdős 827 • four-site extensions inside an independent 18-set

Standalone Lean 4.33.1 with Std. Run lean RadiusFour.lean.
The new sections at the end are Sites827.Rect.Extension and LocalFour.
Earlier headers describe preceding stages. The new results need no order
or square-root hypotheses beyond the characteristic-zero field and Config.

Let X be an independent set of 18 sites in a counterexample. Every five
sites of X have a unique pair of equal-radius triangles up to order, with
exactly one common vertex. Call this vertex the collision center.

For four sites U in X, E(U) counts x in X outside U for which x is the
collision center of U together with x. For d in U take the radius of
the triangle remaining after d is deleted. Call d blocked if its missing
partner at this radius lies among those three sites. Write B(U) for the
number of blocked sites.

* Extension.exactExtensions gives E(U) = 2 + B(U). For a center a in U
  there is exactly one d such that the triangle through x is adx. Of
  the three candidates a for each fixed d, exactly one fails if d is
  blocked, and none otherwise. All successful roles give different x.
  Thus 14 - E(U) = 12 - B(U), and 2 ≤ E(U) ≤ 6.
* Extension.exactTotal and proportions count ordered lists. Over 73,440
  ordered bases the sum is 205,632. At least 14,688 bases have E=2 and
  at least 14,688 have E≥3. Every unordered base occurs 24 times.
* LocalFour.triple42 and localDistribution refine this for every fixed
  triple T. For the 15 possible fourth sites x the values E(T ∪ {x})
  sum to 42 and B(T ∪ {x}) sum to 12. At least three have E=2 and at
  least three have E≥3. The proof uses the unique missing radius for
  each pair and counts extensions centered at each of the three fixed
  sites. Exchanging the last two sites accounts for the other centers.

These are conditional constraints. The existence of an independent
18-set has not been decided, and the independence bound remains 18.
-/
/-!
# Erdős 827 • rigidity of an independent set of size 18

Standalone Lean 4.33.1 with Std. Run lean RadiusEighteen.lean.
The new sections at the end are Sites827.Rect.Leave, PartialMax and
Rigid. Earlier headers describe the preceding stages.

Assume a 37-site counterexample with an independent subset of 18 sites
in the graph of active completion pairs. Radii are represented by their
squares. The combinatorial arguments need only the characteristic-zero
field and Config hypotheses. The sign analysis uses the ordered field.

1. For a fixed triangle abc, link d to e when ade has the same radius.
   At a these links form a matching on the other 17 sites, including
   the edge bc. At most 14 choices of d outside abc admit an e.
   Equality is forced by the count of ordered five-site selections
   since 8 (18)_5 = 120 * 14 (18)_3. See Leave.exactRow and Rigid.ways8.
   Rigid.uniqueCollision pins down the common vertex and radius and
   the roles up to the eight symmetries of one collision.

2. At any radius used at a, exactly 16 neighbors occur. Thus at least
   17 sites participate. With only 17, the count 17*16 of ordered
   triangles would not be divisible by 3. Leave.allUsed rules this out.
   Rigid.counts18 gives 288 ordered triangles (48 unordered) and 9
   missing pairs per radius. Leave.missingOne proves the missing pairs
   are a perfect matching. Leave.seventeen and Leave.omittedColor give
   17 radii and exactly one missing radius per pair. Hence the 17
   perfect matchings partition all 153 pairs.

3. PartialMax adapts the earlier signed-area argument. A directed pair
   earns at most three credits when covered at the maximum radius and
   at most four otherwise. The total is at most 18*(16*3+4)=936.
   At least 308 sign assignments are live and each earns at least
   three credits. Rigid.maximum18 gives a total of 924 to 936, with
   at least 296 live assignments earning exactly three credits.

These conditions have not been shown inconsistent. The proved bound
on independent set size remains 18.
-/
/-!
# Erdős 827 • excluding the independent set of size 19

Standalone Lean 4.33.1 with Std. Run lean RadiusMaximum.lean.
The new sections at the end are in Sites827.Rect.Apex. Earlier
headers describe prior results. The configuration has 37 labels and
uses a linearly ordered field of characteristic zero. The new results
do not assume that positive elements have square roots.

Main statements
* noMaximumSystem. In a subset of at least four distinct sites, the
  triangles of maximum squared circumradius cannot cover every pair of
  sites exactly once. This theorem does not require the counterexample
  hypothesis. Its formal domain is subsets of the given Config.
* independent18. In a counterexample every independent set of the
  active completion pair graph has size at most 18.
* cover19 and matching10. Every vertex cover has at least 19 sites,
  and there are at least 10 pairwise disjoint active completion pairs.

Proof guide for noMaximumSystem

Assign a sign to each of n sites. Multiply the oriented double area of
each triangle by the signs of its three vertices. Call i → j a front
if all remaining sites give positive signed area with i,j in this order.
A sign assignment is live when it has a front.

1. At least n(n-1)+2 assignments are live. There are four on two sites.
   When adding i to m sites, every live assignment extends in at least
   one way. At least 2m assignments extend in both ways. With the new
   sign fixed positive, choose j and its sign, then choose the other
   signs to make i → j a front. These assignments are distinct by
   uniqueOut. Flipping i gives j → i. See growth and lower.

2. Suppose the maximum triangles form a Steiner triple system. Give
   credit to i → j unless its unique third site k satisfies both
   k → i and the absence of j → k. Every live assignment earns at
   least three credits. The determinant identity prodD gives a strict
   order along a front and hence a predecessor (before). Two successive
   sites cannot both lose credit, by uniqueness of the third site.
   The short cycles are handled explicitly in threeGood.

3. Each directed pair earns at most three credits across all assignments.
   Its two signs determine the rest if it is a front. For the circle
   of its maximum triangle i,j,k let o be the center and r its squared
   radius. For any external site x, replacing k by x strictly decreases
   the radius by uniqueness. The chord and power identities in centerSq
   and powerId give
     area(i,j,x) * area(i,j,o) < 0  iff  d(x,o) > r,
   where d is squared distance. The same test applies to j,k and k,i.
   Thus the three side partitions agree up to reversal. The Boolean
   calculation bits selects one of the four sign choices for i,j that
   forces k → i and prevents j → k whenever i → j holds. See lost.

Consequently 3(n(n-1)+2) ≤ 3n(n-1), a contradiction. For n=19 this
would require at least 1032 credits with at most 1026 available.
The earlier palette19 supplies the forbidden system by taking the
largest of the 17 squared radii.

This excludes the equality case for the earlier independent-set bound.
It does not rule out all counterexamples to the original problem.
-/
/-!
# Erdős 827 • independent sets of active completion pairs

Standalone Lean 4.33.1 with Std. Run lean RadiusIndependent.lean.
The new proofs are in Sites827.Rect.IndependentStudy at the end.
Earlier headers describe prior results. The new results need no order or
square-root hypotheses beyond the characteristic-zero field and Config.

For a 37-site counterexample S, take a list xs of n distinct sites with
no active completion pair among them. This is independence in the graph
defined on the entire configuration. A common side witnessing activity
may lie anywhere among the 37 sites.

* uniqueThird and onlyVertex show that no side has two completions of
  one radius in xs. Every five sites in xs must therefore have two
  triangles of the same radius meeting in exactly one vertex.
* independent19 counts incidences between ordered draws of five sites
  and ordered roles (a,b,c,d) with triangles abc and ade of equal
  radius on the drawn set. There are at least eight role assignments
  per draw. Each assignment determines e uniquely and hence accounts
  for at most 5! orders. Thus 8 (n)_5 ≤ 120 (n)_4 and n ≤ 19.
* fullHits and extend19 show that equality forces every assignment to
  extend. system19 and palette19 imply exactly 17 squared radii, each
  giving a Steiner triple system on all 19 sites. No existence of such
  a planar realization is claimed.
* cover18 and matching9 show that at least 18 sites are needed to meet
  all active pairs and at least nine disjoint active pairs exist.

These are necessary conditions. They do not exclude every counterexample.
-/
/-!
# Erdős 827 • at least 30 active completion pairs

Standalone Lean 4.33.1 with Std. Run lean RadiusJoint.lean.
The new section starts at interCount. Earlier headers describe prior results.

In a 37-site counterexample each set of five has a circumradius collision.
An unordered completion pair is active if it has positive cost. Its cost
counts common sides for which the two triangles have equal circumradii.
The ordered field K has characteristic zero and positive square roots.

Main results in Sites827.Rect
* active30 gives at least 30 active completion pairs.
* light12 gives at least 12 pairs with costs from 1 to 154 inclusive.

Proof guide
* necessaryPeak and activeMass require total cost at least 5218.
  heavy18 limits the number of pairs of cost at least 155 to 18.
  If every cost is at most 192, then 29 pairs give at most
  29*154 + 18*(192-154) = 5150, by matchMass.
* Otherwise chooseGroup selects a rectangular hyperbola for a large
  remaining cost. The thresholds 211, 193 and 176 guarantee at least
  16, 15 and 14 sites respectively. Each k-site chart supplies at least
  k-10 antipodal pairs by manyPairs. All these pairs are active.
* interCountTwo proves that distinct charts sharing an antipodal pair
  have only its endpoints in common. lossBound and trim control the
  number of pairs already charged. On three charts, threeRoom bounds the
  sum of their sizes plus twice the number of potential overlaps by 49.
* savings converts groupBudget to linear inequalities on the cost of
  each newly counted group. jointBound removes up to three groups and
  bounds the remainder. jointArithmetic handles the three-group case.
  The final results use only propext, choice and Quot.sound.

These are necessary conditions. The general counterexample has not
been ruled out.
-/
/-!
# Erdős 827 • completion pairs sharing an endpoint

Standalone Lean 4.33.1 with Std. Check with lean RadiusEndpoint.lean.
The new section begins at cliqueLink near the end. Earlier notes describe
prior stages. We count unordered sides for which the two completions have
equal circumradius. Each side contributes once to the cost of that pair.

* closeStar gives clique components. exclusive prevents any side from
  contributing to two distinct pairs that have a common endpoint.
* endpointBudget counts sides for one pair in the presence of a clique
  for its rival. If the first pair has a closed clique of size n and
  the rival has a chart with m interior sites, set r = 37 - (n+m).
  At most r vertices outside both cliques can contribute. Each has at
  most one neighbor in the rival clique. flipD counts these cross edges
  from the outside. For a degree cap L outside the first clique, twice
  the first cost is at most n(n-1) + r(min(r,L)+1).
* bothWide upgrades two costs at least 155 to charts of at least 15
  sites apiece. curveCap20 under the counterexample hypothesis then
  bounds the smaller interior size n between 13 and 18. Its doubled
  cost is at most n(n-1)+(37-2n)(38-2n), at most 308.
* heavyMatching and heavy18 give disjoint endpoints and at most 18
  pairs of cost at least 155. These use positive square roots in K.
* loadCap, loadTotal and endpointSpread give endpoint incidence bounds
  without the square-root hypothesis. The spread uses necessaryPeak.

The matching and spread results are necessary conditions. This file
does not derive a contradiction for every configuration.
-/
/-!
# Erdős 827 • global counting by completion pairs

Standalone Lean 4.33.1 with Std. The final three sections in Sites827.Rect
begin at realPart, duos and group. Earlier notes describe previous stages.
A completion pair {c,e} contributes one collision for each side {i,j}
such that ijc and ije have the same squared circumradius. It is active
if its contribution is positive. Pairs are unordered throughout.

* globalCount equates the sum of these contributions with collisionCount.
  For a fixed side and radius there are at most two completions. Exchanging
  the two finite sums counts every collision exactly once.
* chartAt converts a high count into many sites on a rectangular hyperbola.
  At 228 sides the degree sum forces a vertex of degree at least 14, hence
  at least 17 sites including both completions.
* projected sends the chart coordinates (x,y) to (x²−y², 2(xy−1)).
  Linked sites and the completion image are collinear. Thus a side outside
  the curve linked to two distinct antipodal completion pairs on the curve
  must itself be antipodal. sharedBudget bounds the two counts together.
  For k = 17 to 20 sites on the curve their sum is at most 450.
* atMostTwo shows that at most two pairs reach 228 sides. Three would need
  three distinct curves with at least 17 sites each and at most four sites
  in each pairwise intersection. This would require at least 39 sites.
* groupBudget handles r distinct antipodal pairs on a k-site curve. Twice
  their total count is at most r(k−2)(k−3) + (37−k)(35−k+r). Each outside
  vertex has at most one neighbor that can repeat across the r graphs.
* active27 combines the bound with the minimum 5218 collisions. It splits
  at 193 and 211 sides and removes one or two groups of pairs as needed.
  Two distinct curves share at most two antipodal pairs. In a hypothetical
  counterexample at least 27 different completion pairs must be active.

The geometric restrictions assume a 37-site configuration with no three
collinear and no four concyclic in an ordered field of characteristic zero
with positive square roots. The overall 37-site question is still open
in this development.
-/
/-!
# Erdős 827 • six ordered parameters suffice and five can fail

Standalone Lean 4.33.1 with Std. The new development begins after the
previous seven-parameter proof, in Sites827.Rect.Six. Earlier notes
describe previous stages. The final theorems are in Sites827.Rect.

* selectSix selects five labels from six or more distinct parameters ≥ 1
  with all ten values of F distinct. fiveTie shows sharpness for this
  selection statement by an exact rational example.
* rainbow11 applies the result to eleven distinct squared parameters,
  choosing between X² and Y² on XY=1. rainbow21 uses at most two sites
  per parameter to find a rainbow five-set within any 21 sites on a
  rectangular hyperbola in a 37-site configuration in general position.
* A hypothetical counterexample therefore has ≤ 20 sites on each such
  curve and ≥ k−10 disjoint antipodal pairs among k sites on the curve.
  With positive square roots, noDense excludes all completion pairs with
  290 or more colliding sides. cap289 gives the equivalent numeric bound.
  These necessary conditions do not settle the general 37-site problem.

Proof guide for sixOrdered

Write W(i,j) = (1+ij)²/(ij). The product of the three edge weights is
F(i,j,k)². Weight uses addition for multiplication of positive scalars.
This permits linear reasoning about products without requiring logarithms.
The inequalities wm and wd express monotonicity and a strict four-point
comparison. For 1 ≤ a, 1 ≤ i < j, wu follows from
  (1+i²)(1+j²)/(1+ij)² < (i+j)²/(4ij) ≤ W(a,j)/W(a,i).
The first strict inequality reduces to positivity of (ij−1)²(j−i)².

For each of the six five-sets there are only five possible ties. The
lemmas block0 through block5 record the consequences of each tie when
the shared parameter moves up or down (tieShift). The ordered additive
group lemma impossible rules out all six blocks holding simultaneously.
The proof is checked by Lean, including the case analysis. It needs no
external solver or numerical oracle.
-/
/-!
# Erdős 827 • seven parameters suffice

Standalone Lean 4.33.1 with Std. The final Sites827.Rect section contains
the new proofs. Earlier notes describe previous stages. Config consists
of 37 distinct sites with no three collinear and no four concyclic.

1. For parameters at least one, shift proves that if F(a,d,x) ≤ F(b,c,x)
   for a < b < c < d, then F(a,d,y) < F(b,c,y) whenever y > x.
   The outside product ad must be smaller than bc. This makes the gap
   strictly increase in favour of the inside pair as the shared point grows.
2. sevenOrdered tests just abcdg, abceg, acefg and adefg for a < ... < g.
   If F(b,c,e) < F(a,b,g), at most one of the first two fails. Otherwise
   shift eliminates three ties in each of the last two. A second use of
   shift makes simultaneous failure impossible. selectEight follows
   immediately from selectSeven.
3. rainbow13 handles 13 distinct squared parameters on the curve by
   choosing either X² or Y² so that seven are at least one. rainbow25
   finds the five sites within any 25 sites on a rectangular hyperbola,
   since at most two sites can give the same X².
4. In a hypothetical counterexample, curveCap24 bounds each curve by 24
   sites. antipodal12 gives at least k−12 disjoint pairs among k sites.
   With positive square roots, cap319 bounds the sides per completion pair.
   A dense pair has a conic class of 19 to 22 other sites. The largest
   permitted cut bound is choose(22,2) + choose(13,2) = 319. atMost12
   bounds the number of dense pairs (at least 290 sides each).
   denseForcesNine gives a further necessary condition for a dense pair.

These results do not settle the unrestricted 37-site problem.
-/
/-!
# Erdős 827 • 33 sites on a rectangular hyperbola suffice

Standalone Lean 4.33.1 with Std. The final Sites827.Rect section contains
the new selection and geometry results. Earlier notes describe previous
stages. The underlying Config has 37 sites in general position.

* rainbow36 and rainbow33 produce a five-site subset of the supplied list
  with all ten triangle circumradii distinct. No exceptional point is used.
  A chart is an affine similarity taking the curve to XY=1.
* representatives retains at least 17 distinct X² parameters from 33
  sites. Either nine are ≥ 1 or nine have reciprocal Y² ≥ 1.
* selectNine uses the sorted parameters a < b < c < u < v < w < z < d < e.
  If F(a,c,d) < F(a,b,e), vary the fourth entry over u,v,w,z,d.
  Otherwise vary the third entry over c,u,v,w,z. In each branch one of
  the five possible ties is excluded by order. Each remaining tie rules
  out at most one candidate. F is proportional to squared circumradius.
* In a hypothetical counterexample, curveCap bounds each curve by 32 sites
  and antipodal16 forces at least k−16 disjoint antipodal pairs among k.
  With positive square roots, cap445 bounds the number of colliding sides
  per completion pair by 445, and atMost16 bounds the number of pairs with
  290 or more sides by 16. The proof uses denseChartBound, which retains
  the cut size from the previous conic construction.

The other cases of the general 37-site problem remain open here.
-/
/-!
# Erdős 827 • antipodal pairs in a hypothetical counterexample

Standalone Lean 4.33.1 with Std. The last Sites827.Rect section gives
the new theorems below. Subset versions of the earlier selection and
measurement lemmas retain membership information for five chosen sites.

For k distinct sites on a rectangular hyperbola, use the affine similarity
in Chart to obtain coordinates XY=1. The hypotheses on S are those of
Config, with 37 distinct sites, no three collinear and no four concyclic.

* rainbow19 finds five sites with ten distinct squared circumradii inside
  any chosen set of 19 or more sites with distinct X² parameters.
* representatives retains one site per parameter. Equal X² at different
  sites forces both coordinates to be opposite. Ends of the extracted
  pairs are distinct and all belong to the chosen set.
* antipodalBound proves k ≤ 18 + number of disjoint antipodal pairs,
  assuming S.Counter (every five sites have a repeated radius).
* pairedSides gives at least (k−2)(k−3)/2 colliding sides for each pair.
* denseForcesThree shows that one completion pair with at least 290
  colliding sides forces three disjoint pairs with at least 171 each.
* nineDense gives nine disjoint pairs with at least 300 sides each if
  k ≥ 27. The last two implications assume S.Counter.

The basic bound works over ordered fields of characteristic zero.
denseForcesThree also requires positive square roots for normalization.
These necessary conditions alone do not rule out a counterexample.
Earlier scope notes describe the successive stages of the development.
-/
/-!
# Erdős 827 • intersections and concentration of collisions

Standalone Lean 4.33.1 with Std. The final Sites827.Rect section adds
the following results to RadiusRectangular. Historical notes follow.

* Chart.coincidence proves that five distinct common sites force agreement
  of the entire curves and their antipodal relations. In coordinates XY=1
  the second equation becomes a polynomial of degree at most four in X.
* Dense means a distinct completion pair giving at least 290 unordered
  sides. denseChart puts the pair and at least 19 more sites on one curve.
  The degree sum gives a vertex of degree at least 17. Its conic contains
  at least 18 side vertices. Exactly 18 would leave only 17 others, with
  no crossing links, allowing at most 153 + 136 = 289 sides.
* commonChart places every dense pair on the same curve as opposite points.
  Two sets of 21 out of 37 share at least five sites.
* matching and atMost18 apply to any list of distinct dense pairs written
  with smaller label first. They have disjoint endpoints, so at most 18
  pairs are dense. No counterexample hypothesis is required.

The geometric count assumes positive square roots in the ordered field.
It does not bound the combined contribution of the remaining pairs tightly
enough to prove the general rainbow five-set theorem.
-/
/-!
# Erdős 827 • rectangular hyperbolas and a structural dichotomy

Standalone Lean 4.33.1 with Std. The two new sections are at the end,
in Sites827.Rect. Earlier project notes describe historical stages.

* rainbowRect finds five sites with ten distinct squared circumradii
  when a squared-distance similarity carries the configuration to xy=1.
  The proof sorts ten squared parameters and avoids five possible ties.
* rainbowLocus handles x²-y²-1=Lxy in similarity coordinates.
* dichotomy normalizes any fixed pair c,e to (±1,0). Either a rainbow
  five-set exists or there is a nontrivial cut without crossing links.
  A link on a,b means abc and abe have the same squared circumradius.
  Only the necessary direction of the conic criterion is used.
* cap bounds the number of such unordered sides per pair by 561 in a
  hypothetical counterexample. heavy forces an isolated vertex above 529.

The last four results assume square roots of positive elements. The base
configuration is 37 distinct sites with no three collinear and no four
concyclic over an ordered field of characteristic zero. The graph results
do not by themselves exclude all counterexamples.
-/
/-!
# Erdős 827 • an obstruction to a universal collision bound

Lean 4.33.1 with Std. The preceding RadiusPeak development is included.
The two additions start at Sites827.Cuts and Sites827.Hyper.
Historical scope notes below describe their respective stages.

Theorem Sites827.Hyper.exactCount gives 10710 collisions for a valid
37-site configuration over any linearly ordered field of characteristic
zero. Thus a universal upper bound of 5217 is false. This example does
not settle the five-point problem. Sites827.Hyper.exampleRainbow checks
a rainbow subset of the same construction over the rationals.

The parameters on xy=1 are 2 through 19 and -2 through -20. Each
opposite pair contributes one repeated radius on every side avoiding
its endpoints. Conversely every repeated radius uses such a pair.
The proof counts 18 times 595 with a finite calculation on the indices.
The geometric and counting arguments use only the standard axioms.
Neither external circle assumptions nor native_decide are used here.

Sites827.Config.spectrumUpper bounds collisions on an arbitrary input
by summing the smaller of the two sign counts within each range of
squared signed cotangents on each chord. The ranges may depend on the
chord. refineSpectrum and spectrumBudget show monotonicity under
additional cuts and domination of the old sign bound. spectrumRainbow
links this certificate to the five-point conclusion. The example above
prevents this family of bounds from giving 5217 on every input.
-/
/-!
# Erdős 827 • the largest deficit and a universal radius

Standalone Lean 4.33.1 with Std. The preceding RadiusNet development
is included. Earlier scope notes describe the results at those stages.
New work begins at Sites827.PeakDeficit.

## Results in Sites827.Config

Count a collision once for each unordered side and squared radius
that admits two distinct triangle completions. Under Config alone,
necessaryPeak proves that a counterexample on 37 sites requires at
least 5218 collisions. Equivalently, rainbowPeak produces five sites
with ten different squared circumradii for counts up to 5217.

At 5218 collisions, universalPeak requires exactly eight dense radii
and a radius with two completions on every one of the 666 sides.
Here dense means at least 234 repeated sides. The proof of entryPeak
also shows that each dense radius has at least 450 repeated sides.

With the additional hypothesis Ordinary37, ordinaryPeak raises the
lower bound to 5219. For ordered fields unitPeak supplies the same
bound and its rainbow corollary given positive square roots and
Unit37. The latter is the external circle theorem described in the
included RadiusOrdinary notes. Its proof is not formalized here.
These results leave the full 37-site claim open.

## Counting argument

The deficit of a dense radius counts ordered sides that do not repeat.
For 5217 collisions the sum of deficits equals 222 plus the number of
ordered repetitions at sparse radii. The shortfall in the mark count
is bounded by the deficit. This sharpens the total excess estimate
and forces every individual deficit to be at most 184. Splitting the
missing-side graph at degree 14 and treating the one-high-vertex case
separately gives peakGraph. At most one deficit exceeds 120. Combining
the two ranges in aggregatePeak forces the net cost above 1702,
contradicting peakLimits.

For 5218 collisions a further split at 644 ordered repetitions rules
out the competing nine-radius count. If no radius is universal, each
dense radius has deficit at least six. A cost of at least 90 per dense
radius excludes deficits above 230. For deficits up to 184 an additional
charge of 48 above 6.9 times the deficit is available. Larger deficits
increase the total number of missing sides enough to compensate for the
lost charge. The contradiction in summit forces a universal radius.
-/
/-!
# Erdős 827 • separating the contributions of sparse and dense radii

Standalone Lean 4.33.1 with Std. The preceding RadiusConcentration
development is included. Earlier scope notes describe earlier stages.
The new section starts at Sites827.Config.volume.

## Results in Sites827.Config

* necessaryNet proves that a counterexample on 37 sites requires at
  least 5217 collisions. Each unordered side contributes one collision
  for every squared radius with two distinct triangle completions.
* rainbowNet gives five sites whose ten triangles have pairwise distinct
  squared circumradii when the collision count is at most 5216.
* endpointSidesNet shows that a counterexample with 5217 collisions
  needs exactly eight distinct squared radii with at least 526 repeated
  sides each. Every other radius in the palette has at most 140.

These statements use Config over a characteristic-zero field. They do
not require an ordinary-intersection theorem. The endpoint and larger
counts remain open in this development.

## Argument

For one radius, write Q for the ordered repeated-side count, G for the
loss and M for the number of oriented link marks. In the rejection count
keep the actual number of marks at Q below 468. The resulting net cost
is G - 4Q there and G + 2M - 4Q elsewhere. Summing gives netDual.
The bounds on the three intervals cut out by 468 and 900 are combined
in netTotals. At 5216 or fewer collisions, netRange forces exactly eight
radii in the top interval, total excess at most 2360 and net cost at most
1543. Each of these eight has Q at least 1102 by narrowNet.

At such a radius consider the graph of sides that do not repeat. Split
its vertices at degree 17. NetDeficit.estimate counts edges between
the two parts to show that the net cost is at least 6.9 times the sum
of missing degrees. The eight radii together have at least 224 missing
degrees. The resulting cost exceeds 1543. At 5217 the separate bound
bandCost still allows the eight-radius conclusion in endRange.
-/
/-!
# Erdős 827 • counting four-cycles by radius

Standalone Lean 4.33.1 with Std. The preceding RadiusTriangle development
is included below. The new section begins with Sites827.Config.major.
The final two theorems use only Config over a characteristic-zero field.

Count one collision for each unordered side and squared radius admitting
two distinct triangle completions. A 37-site configuration in which every
five sites have an equal-radius pair of distinct triangles requires at
least 5214 collisions. In particular this rules out the 5166 case without
an ordinary-intersection hypothesis. Larger counts remain open here.

For a link four-cycle the outer sites form a parallelogram. Their coordinate
sum determines twice the sum of an opposite pair. Thus any realization on
the same sites has the same four boundary edges (onRim). Each edge has
at most two completions at a fixed radius, and the remaining entry of
a mark is recovered by mateSpec. This gives eight slots per multiply
covered quadruple and dense radius (billBound). The cutoff 468 counts
oriented repeated sides. Below it, requestUpper pays directly for marks.
The second cutoff 998 strengthens the cost when eight radii are large.
The inequalities focusDual, lightCost, highCost, minorPrice and totalTight
are combined by concentrateNum. Earlier conditional results are retained
for reference. Neither final proof uses them as assumptions.
-/
/-!
# Erdős 827 • the triangle of exceptional sides

Standalone Lean 4.33.1 with Std. The preceding RadiusMissing file is
included. The new section starts at Sites827.Config.totalSingles.
Earlier bounds describe the corresponding stages of the development.

A side repeats at a squared radius when it has two triangle completions
at that value. A single side has exactly one such completion.

## Scope of the results

Config.notFour uses the coordinate assumptions alone. No radius can
repeat on exactly 662 of the 666 sides. In fact single sides have even
degree at each site, so if there are any, at least three are needed.
With 662 repeated sides the number of singles would be 0, 3 or 4.
None makes twice 662 plus that number divisible by three, as required
by counting triangle incidences.

Config.fourPatterns uses Ordinary37. In a counterexample with S = 5166,
there must be at least four distinct squared radii for each of which
663 sides repeat and the remaining three sides are single. Those three
sides form a triangle. Its vertices may depend on the radius. The proof
sharpens the earlier graph costs and charges for a side that has no
completion, which is more expensive than a single side.

Config.threeFamilies uses square roots of positive elements and Unit37,
the 37-center instance of Pinchasi's theorem cited below. For at least
three distinct radii on the same centers, every pair of circles crosses
and exactly three pairwise intersections are ordinary (incident to just
two circles). The theorem states the exact pair-by-pair property. For
each of the triangle's three sides there is a unique ordinary point, and
all other sides have none. To exclude tangency we drop the smallest of
the four values. The proof reflects a known circumcenter in the midpoint
of a single side to obtain the ordinary point.

The lower bound 5166 for the real plane still uses the published circle
theorem as an explicit input. No proof of that theorem is included here.
The case S = 5166 and the general five-point claim remain unresolved.
-/
/-!
# Erdős 827 • how many sides can repeat at one radius?

Lean 4.33.1 with Std. The preceding RadiusOrdinary file is included
below. The new development starts at Sites827.Config.localNumStrong.

## Main results

For a fixed squared radius r, a repeated side has two distinct triangle
completions at r. The collision count S counts those sides over all r.
Config.unitBound collects the following results for 37 sites.

* Every radius has at most 663 repeated sides out of 666.
* Every counterexample has S ≥ 5166.
* At S = 5166 a counterexample needs a radius with exactly 662 or 663
  repeated sides.
* At S ≤ 5165 there are five sites whose ten triangles have distinct
  circumradii.

These statements use two explicit inputs, square roots of positive
elements and Unit37, the 37-circle instance of Pinchasi's theorem
cited in the next section. Lean checks the reduction, not that published
theorem. The results forceNext and near use only Config and the specified
count and counterexample assumptions. The general conjecture remains open.

## Proof outline

At a fixed radius take the complement of the graph of repeated sides.
Its degree sum D is 1332-Q. Split the vertices at missing degree 14.
Let h count the high vertices, x and y sum the high and low degrees,
and c count edges between the two groups. Then x ≤ h(h-1)+c and c ≤ y.
A low vertex of degree d with j high neighbors satisfies j ≤ min(d,h).
Using this in the local quadratic cost estimate yields two aggregate
inequalities. Deficit.finish checks the integer cases for h. In particular
the cost is at least 7D+54 for 84 ≤ D ≤ 270. A sharper estimate using
the distance from multiples of 18 controls the allowable range of D.

For the upper limit on repeated sides, Pinchasi rules out zero missing
sides. Sides with a single completion have even degree at every vertex,
so if any occur, they involve at least three vertices of degree at least
two. If none occur, the number of repeated sides is divisible by three
by counting triangle incidences. Either way at least three sides are
missing. The endpoint lower bound follows from the cost estimates.
-/
/-!
# Erdős 827 • universal radii and ordinary circle intersections

Standalone Lean 4.33.1 with Std. The preceding RadiusBalance development
is included. New work begins at Sites827.Ordinary37. Earlier numerical
bounds describe the corresponding stages.

## Scope

Config.forceEntire uses Config alone. A 37-site counterexample with at
most 5164 collisions would have a squared radius r with Q(r)=1332 in the sense
that every one of the 666 sides has two completions at that radius.
The prior unconditional Lean lower bound of 5163 remains available.

Config.fromUnitCircles proves the stronger bound 5165 and its rainbow
corollary with two explicit inputs for a linearly ordered field:
positive elements have square roots, and Unit37 holds. Unit37 is the
37-center specialization of the following published real-plane result.

R. Pinchasi, Gallai–Sylvester Theorem for Pairwise Intersecting Unit
Circles, Discrete & Computational Geometry 28 (2002), 607–624, Thm. 1.1.
https://doi.org/10.1007/s00454-002-2892-3

The paper's exceptional arrangement has four circles. This file does
not formalize Pinchasi's theorem or instantiate the real numbers. There
is no axiom declaration for that theorem. The 5165 result for the real
plane uses the published theorem. The general five-set claim remains open.

## Argument

For S ≤ 5164 the total excess is at most 2493. The vertex balance bound
forces each Q to be at most 248 or at least 1084. Exactly eight radii
are in the latter group. If none is universal, write d = 1332-Q for
each of the eight. For d below 84 the repeated-side degrees constrain
the cost via smallCost. For d from 84 through 248 use the quadratic
moment bound in wide. Summing two linear inequalities contradicts the
cost budget both when at most one radius is in that latter interval
and when at least two are.

At a universal radius draw one circle centered at each site. The two
triangle completions on a side yield distinct circumcenters by NoFour.
These are the only intersections of the corresponding two circles by
threeCenters. Each lies on a third circle centered at its completion.
Thus no intersection belongs to exactly two circles. Scaling to unit
radius contradicts Unit37. The reduction and scaling are checked below.
-/
/-!
# Erdős 827 • balancing the triangle counts at each vertex

Standalone Lean 4.33.1 with Std. The previous RadiusCycles development
is included, followed by new work starting at Sites827.Config.delta.
Numerical thresholds in earlier sections describe the earlier results.

## Main additions in Sites827.Config

* necessaryBalance proves that every 37-site counterexample has at
  least 5163 collisions. A collision counts a side and a squared radius
  with two distinct triangle completions.
* rainbowBalance gives five sites with all ten triangle radii different
  if the collision count is at most 5162.
* universalRadii shows that at 5163 collisions a counterexample needs
  at least four distinct squared radii, each of which has two completions
  on every side. The earlier theorem atMostTwo makes this exact.

The results use the coordinate and general-position hypotheses of Config
over a characteristic-zero field. No auxiliary geometric hypotheses are
needed. The proof does not exclude four such radii, nor does it settle
the general five-point conjecture.

## How the count improves

At vertex a write m(a,r) for the number of triangles through a with
squared radius r. The sum over radii is 630, a multiple of 18. Write
gap(m) for distance to the nearest multiple of 18. The local excess
cost is at least 16 gap(m). By the triangle inequality for gap, all
other radii together pay at least 16 gap(m) as well. This permits a
stronger degree inequality for any one radius using the entire budget.

For each r let Q count ordered sides with two completions at r and let
T be the total excess over all sites and radii. The graph moment bound
now gives Q(1332-Q) ≤ 108 T. At 5162 collisions T ≤ 2100, so Q ≤ 200
or Q ≥ 1132. Summing the original radius costs with this gap forces
a contradiction. At 5163 the corresponding alternatives are Q ≤ 222
or Q ≥ 1110, with exactly eight radii in the latter group.

Every vertex with all 36 incident sides repeated at r is adjacent in
the repeated-side graph to every other vertex. This bounds the degrees
from below when there are many such vertices. The lemmas densePrice
and fixedPrice give an additional cost for each of the eight radii
with Q strictly below 1332. At most four can incur that cost.
-/
/-!
# Erdős 827 • excluding repeated-side five-sets from the pair count

Lean 4.33.1 with Std. The previous RadiusChords development is included.
The two new sections begin at Sites827.Mark and Sites827.Config.fourEdges.
Earlier scope notes and numerical bounds describe previous stages.

## Results in Sites827.Config

* necessarySquare: a 37-site counterexample has S ≥ 5162, where S counts
  unordered sides with two completions, once per squared radius.
* rainbowSquare: if S ≤ 5161, some five distinct sites have all ten
  triangle radii different.
* endData, seven, shared: at S=5162 a counterexample has at least 225
  full vertex-radius pairs. Some site has at least seven distinct full
  radii and some radius is full at at least 29 sites. A pair is full if
  all 36 sides through the site have two completions at that radius.

These theorems use only Config over a characteristic-zero field and the
indicated hypotheses. They require no supplied graph, hull, angle, or
incidence data. The existence of such full radii is not ruled out.
The full five-point conjecture remains open in this development.

## Counting argument

Fix an apex a and squared radius r. On the other 36 sites put an edge bc
when abc has squared radius r. Each vertex has degree at most two. Let m
count edges and q count degree-two vertices. Mark each oriented edge bc
whose endpoints both have degree two. Its radius is determined by abc.
There are at least 4q-2m marks in the link.

Write be and cf for the other incident edges. When e=f, the four sites
carry at least three distinct repeated-side records. Otherwise be and cf
give an ordered pair of disjoint edges on a five-set already covered by
a repeated side. Removing such pairs preserves coverage of clean sets.
Each removed pair accounts for at most two marks. Selecting the smaller
eligible endpoint recovers one mark directly. Any additional one forces
a four-cycle, hence a parallelogram with two repeated diagonals by square.
For each such outer set there are only 33 possible apices. At a fixed
apex the cycle is unique, since any second cycle shares an edge, fixing
the radius, and no degree can exceed two. This gives 132 slots per set.

The theorem dual combines the two counts with the Boolean cube shadow
estimate. The repeated-side graph moment bound applied to the excess
cost at each radius gives totalTight, split at degree sum 998. Integer
rounding in tightNum yields 5162. The residual cost of a nonfull link
with positive q is at least 30, which constrains the endpoint case.
-/
/-!
# Erdős 827 • signed cotangents and repeated radii through a vertex

Standalone Lean 4.33.1 with Std. The preceding RadiusOneVertex file is
included below. New proofs start at Plane827.dotAt. The geometric sign
statements use a linearly ordered field. As before, Config has 37 sites.

For directed side ab and third site c, the signed cotangent is the dot
product at c divided by the oriented double area abc. For circumcenter o
this equals twice the oriented double area abo divided by |a-b|².
The centers of two completions of the same radius reflect in the midpoint
of ab. Hence the signed cotangents are opposite and nonzero (cotPair).
The theorem pairedView transfers this to the earlier angle pairing rule
for any decoder F with F(t)+F(-t)=1. It does not construct an angle measure
or prove the polygon angle identities.

Config.signs bounds collisions per side by the smaller sign class.
Config.rainbowBudget applies the sum of those bounds capped at 17.
For an oriented supporting edge with all other sites to the left,
supportBound charges each collision to a distinct site strictly inside
the diameter disk. In particular an empty such disk rules out any repeat.

Write S for collisionCount. A full pair (a,r) means every one of the
36 sides ab has exactly two completions at squared radius r. Let F count
full pairs. In a counterexample, fullThreshold proves

    4568760 ≤ 906 S + 180 F.

Indeed each nonfull link has m ≤ 35, and its loss is at least
m(36+q-2m)+(36-m)q ≥ q. Full links subtract 36 from this q bound.
The earlier shadow and ordered-pair estimates then give the inequality.
At S = 5005 there must be at least 191 full pairs, with six distinct
radii at a single site (manyFull, commonRadii). If there are no full
pairs then S ≥ 5043 (noFull). At S ≤ 5967 some radius at one vertex
has at least 24 triangles and at least 12 twice-completed sides (twelve).

These are necessary conditions. No impossibility of full pairs is assumed
in the general bound or established here. The general theorem remains open.
-/
/-!
# Erdős 827 • counting pairs of triangles meeting at one vertex

Standalone, Lean 4.33.1 with Std. The previous RadiusLabels file is
included below. The new development begins at Sites827.Edge.
The four final results are in Sites827.Config.

* necessary: if every five sites have two different triangles with the
  same squared circumradius, then 5005 ≤ collisionCount ≤ 11322
  (the upper bound is the earlier theorem upper).
* rainbow: at most 5004 collisions suffice for a rainbow five-set.
* largeLink: in a counterexample at least 13 triangles through some
  site share a squared radius.
* largeLinkSmall: this rises to 24 for collisionCount ≤ 5967.

A collision counts an unordered side and a squared radius with two
completions. None of these four proofs uses convexity or extra angle
data. They leave the full 37-site claim open.

Proof outline. Each clean five-set in a counterexample supplies two
ordered pairs of disjoint link edges at a common apex and radius.
The tags recover the set and distinguish its two orders. With m edges
and q vertices of degree two, the pool size P is at most m(m-1)-2q.
The loss 34m+32q-2P is at least (36q-q²)/2. At fixed radius the q's
are degrees in the graph of twice-completed sides. Its moment bound
gives 144G ≥ Q(1332-Q) for the sums G of losses and Q of degrees.
Split at Q=686 and count the radii above or at that threshold. The
integer count is either at most seven or at least eight. Combining
both cases with the five-set shadow bound yields the cutoff.
-/
/-!
# Erdős 827 • collision labels from coordinates and a five-set bound

Lean 4.33.1 with Std. The previous RadiusSites development is included
below, followed by this extension beginning at Sites827.encode. Scope
notes within older sections apply to those stages.

## Results that use only Config

Config is a labelled set of 37 coordinate pairs with injectivity, nonzero
squared distances between different sites, no three collinear and no four
concyclic. The arithmetic uses a characteristic-zero field. Over the reals
equality of squared radii is equivalent to equality of radii.

Sites827.Config.manyClean constructs at least 106227 distinct five-site
subsets without two equal-radius triangles sharing a side. It requires no
counterexample assumption and no supplied graph, hull, or angle data.
It does not exclude equal-radius triangles meeting only at one site.
Config.manyFree shows that in a counterexample each of these sets must
contain a pair of the latter kind with no cross edge in the link.

Each repeated side is enumerated once in increasing endpoint order and
once per squared radius with two completions. A 37-bit trace stores its
four sites. An index from 0 to 5 stores the side among the six unordered
pairs of those sites. Theorems uniqueTickets, lengthTickets, rankTickets
and ticket prove injectivity, count, size and completeness. The list
feeds the Boolean cube directly. For a triple with z extensions use
z²+30 ≥ 11z in the shadow calculation. For S collisions at most
(125S+30·7770)/5 five-sets are covered. At S ≤ 11322 this leaves at
least 106227 of 435897. The earlier quadratic gives the stronger count
248757 when S ≤ 5967. The theorem differentSets excludes repeats even
when comparing the subsets without regard to their list order.

## Conditional result

Sites827.Config.fromLabels derives the hull-sensitive lower bound using
the generated tickets. It removes the supplied Marked list, its uniqueness
and coverage obligations, the prior vertex-label size proof, and the
separate collision witnesses for triangles and four-cycles. Config.totalM
obtains the size directly by counting all 630 triples through one apex.

Remaining inputs include an enumeration of line graphs with their matching
statistics, endpoint views, pair representation, triangle and square tag
uniqueness, geometric realizations of square tags, and the hull and angle
data. The result at k=37 is still conditional. No end-to-end proof of the
rainbow five-point statement is claimed.
-/
/-!
# Erdős 827 • constructing radius links from 37 labelled points

Lean 4.33.1 with Std. The extension begins at namespace Sites827, after
the previous development included below. The earlier introductions refer
to their respective stages. Search for Sites827 or the final fromSites.

## Geometric input

Config K has 37 labelled coordinate pairs over a characteristic-zero field,
injectivity, nonzero squared distances for different labels, noncollinearity
for every triple, and no four concyclic. Squared radius is used throughout.
The palette is finite. Zero from degenerate triples is harmless since each
edge is separately required to be a genuine triangle.

## Verified without a supplied graph model

* Config.rad and spec choose the squared radius and prove its characterization.
  Config.degree, cap and all35 count the completions at every radius.
  Config.singles partitions all 35 completions into singletons and doubletons.
* Config.fan, orderedFan and validAll compute the repeated-site, mixed-edge
  and loss statistics and supply the earlier Fan.Valid proof. Order allows
  any permutation of the 36 neighbors and a choice of hull flags. Neither
  cyclic order nor actual hull membership is inferred from coordinates.
* Config.collisionCount sums the number of doubleton classes on each
  unordered chord. Config.double proves the ordered count identity.
  Config.upper proves collisionCount ≤ 11322 from Config alone.
* Config.coverage proves that two equal-radius triples on five sites with
  no four-site collision yield both orders of disjoint edges with no cross
  edge. Config.lineFree verifies the corresponding common-neighbor test.

## Integration and remaining assumptions

Config.cover derives the previous Boolean-cube coverage hypothesis from
the counterexample assumption and the local interfaces Records and Realizes.
The latter uses oriented endpoint functions chosen per represented pair.
Theorems firstTotal and secondTotal derive the two global count identities
from Matches, a permutation of the lists of site-radius statistics.

Config.fromSites concludes floorBound k ≤ X.collisionCount, using k from
23 to 37. It still requires a compatible ticket and line-graph encoding,
including labels, uniqueness and local incidence, the coordinate chart
data, and the weighted partition with signed angle identities. These are
explicit arguments, not constructions from Config. In particular k is an
input here, not the result of a convex hull algorithm. The lower bound at
k=37 is conditional. This is not a proof of the five-point theorem.
-/
/-!
# Erdős 827 • checked consequences of incidence, angle and hull data

Build with Lean 4.33.1 using only Std. The new development follows the
previous RadiusDispersion file, which is included here in full. Earlier
scope notes refer to their respective stages.

## Entry point

TripleCharge.fromFans proves the hull-sensitive lower bound in the table
below for the number of records. TripleCharge.convexValue evaluates the
lower bound to 5755 at k=37. This file does not establish an unconditional
bound for all planar configurations.

## What Lean checks in this extension

* HullLoss827.Fan.aggregate bounds the weighted count at a single apex.
  The proof sorts weights, bounds a filtered sum by a prefix sum, exchanges
  the two finite summations and cancels the constant part. The theorem
  weightedBound then sums over apices and applies the chord penalties.
* Plane827.conic derives the conic equation from circles in coordinates
  with one diagonal normalized to ±(1,0). Plane827.commonChart constructs
  a single linear map into xy=1 given a nondegenerate witness and square
  roots of positive field elements. Plane827.transfer transports linear
  functionals. These are separate lemmas. They do not build Charts.
* Plane827.apexCount bounds the number of apex choices using two supplied
  sorted branch lists and supporting linear functionals. The second list
  uses reflection through the origin. TripleCharge.capacity uses these
  bounds to count the square labels in 56 slots instead of 132.
* Angle827.strict proves the score cancellation and strict integer estimate
  from lists of signed angle data. The graph and shadow arguments feed into
  TripleCharge.sharpen and then fromFans.

## Open formalization work

The input of fromFans consists of finite data. No constructor from a set
of 37 real points in general position is claimed here. In particular:

1. Construct the incidence labels and prove their uniqueness, five-set
   coverage and compatibility with the actual chord multiplicities.
2. Obtain Charts from the normalized geometric lemmas, including sorting
   the two lists of exposed hull points and ranking the actual apices.
3. Derive Angle827.Data.paired from Euclidean geometry and prove polygon,
   sides and angles for the cyclic hull order. These are explicit premises.
4. Instantiate Fan.Valid and Partition, verify the gap partition, and
   identify the two totals hits and loss with the incidence model.

The #print axioms commands audit proof dependencies, not the existence
of inputs satisfying the hypotheses.
-/
/-!
# Erdős 827 • hull-sensitive lower bounds for 37 sites

A putative counterexample has 37 real planar sites in general position and
no five-set with ten distinct circumradii. S counts unordered equal-radius
pairs of triangles sharing a side. For k hull vertices the new bounds are

    k       23   24   25   26   27   28   29   30   31   32   33   34   35   36   37
    S ≥   5217 5224 5231 5243 5257 5277 5299 5328 5363 5405 5454 5513 5582 5664 5755

For k=37 the upper bound is 5967. The two estimates leave a gap.

Lean 4.33.1 Std. The new code is in HullLoss827. The later sections include
the earlier Hull827 and Plane827 files. Lean checks the finite weight
certificates, the local link inequality, the shadow and line arithmetic,
and the table. The construction and summation below, including the conic
argument and the hull-angle identity, are written mathematical proofs.
There is no end-to-end Lean theorem from a planar set to this table.

## Limiting the number of apex choices for a four-cycle

As proved in Plane827.square below, the four outer vertices form a
parallelogram. Translate its center to zero and write the vertices in
order as u,v,−u,−v in complex coordinates. For apex a, the triangles on
the side av completed by u and −u have equal radii. By the signed angle
argument in Hull827 their directed angles at u and −u add to zero modulo
π. Multiplying the two complex ratios shows that
(a²−u²)/(v²−u²) is real. Hence a, ±u, ±v all lie on the inverse image
under squaring of the real affine line through u² and v². It depends only
on the four-set because the diagonal pairing is unique.

If the line passes through zero its inverse image is two perpendicular
lines, impossible for five sites with no three collinear. Otherwise rotation
and scaling put the inverse image in the form xy=1. The two branches both
contain sites since they contain antipodal pairs. Each branch contains
at most two vertices of the full convex hull. Indeed, for 0<x<y<z and
t<0 write P(s)=(s,1/s). Then P(y) is strictly inside the triangle
P(x),P(z),P(t). The orientation of P(i),P(j),P(l) has sign that of
(j−i)(l−i)(l−j)/(ijl), giving the three strict side tests. Negation
gives the other branch. Thus this conic contains at most 4+(37−k) sites.
After the base is removed at most 37−k possible apices remain.

For each fixed apex and base there is at most one cycle by the shared-edge
argument below. It creates four ordered opposite pairs. Every base supports
at least two records, hence D ≤ 4(37−k)H ≤ 56H for k ≥ 23. With T ≤ 24J
and F the total mixed-edge count, LinkBound.sharpSum gives the input line
of price, using total m=23310 and total q=2S. Using the same W,H,J, shadow
and coverage bounds as TripleCharge gives

  4568760 + 5(G−F) + 36H + 356J ≤ 876S.

## Weighting the neighbors of each apex

Fix k in the table, p=profile k and A=peak p. For each hull apex give the
two neighbors at cyclic distance d the weight w_d in weights p (listed
from d=18 down to 1). Only d ≤ 18−p have w_d different from A. For all
these gaps 2d<k, as is checked below. Give all remaining sites weight A.
This gives the multiset slots p with two copies of each weight. At each
interior apex give all neighbors zero weight.

For an apex and radius let q,h count degree-two and degree-zero neighbors.
Then l=q+h, 2m=36+q−h, and e ≤ min(2q,36−l). The sum of the weights at
these l neighbors is at most the sum of the largest l entries. The
certificate and localBound bound it above by 2p(g−e) since

  2(g−e) = l(36−l) + 4qh − 4e.

This also works for an interior apex since g−e ≥ 0 by the same identity
(or LinkBound.mixedLoss). Include every radius even at empty links.

Let R count the distinct radii on the entire set. For fixed ordered sites
a,b write s_ab for the doubleton count on that chord. Neighbor b has
degree one in exactly 35−2s_ab links at a. Thus its weight is counted
R−35+2s_ab times. The constant term sums to zero at each apex. Summing
the local bound and dividing by two gives

  p(G−F) ≥ ∑_{a≠b} w_ab s_ab ≥ 2AS − cost(k).

Indeed the lost weight for interior apices costs at most A·17·36·(37−k).
For each short gap d the loss is at most 2(A−w_d) min(17k,(72−k)d−1)
by the signed-angle gap bound below. Each chord occurs in both directions.
Combining these inequalities gives the table. For example, at k=37,
p=4 and A=72. Dividing by p gives G−F ≥ 36S−112752, forcing
696S ≥ 4005000 and hence S ≥ 5755.
-/
namespace HullLoss827
set_option maxHeartbeats 3000000

def profile (k : Nat) : Nat :=
  ([17,17,17,16,16,15,14,14,13,12,11,10,9,7,4][k-23]?).getD 17

def peak (p : Nat) : Int := if p = 4 then 72 else 2*(18-(p:Int))*(p-2)
def weights (p : Nat) : List Int :=
  (List.range 18).reverse.map fun i =>
    if i ≥ 18-p then peak p else
    if p = 4 && i ≥ 10 then 48 else (p:Int)*(4*i-30)
def slots (p : Nat) := (weights p).flatMap (fun x => [x,x])
def top (p l : Nat) : Int := ((slots p).take l).sum
def check (p : Nat) : Bool :=
  (slots p).length == 36 && (slots p).sum == 0 &&
  (slots p).all (fun x => x ≤ peak p) &&
  ((slots p).zip (slots p).tail).all (fun x => x.1 ≥ x.2) &&
  (List.range 37).all fun l => decide
    (top p l ≤ (p:Int)*((l:Int)*(36-l)-4*min (2*(l:Int)) (36-l)))

theorem certificate : (List.range 15).all (fun i => check (profile (23+i))) = true := by
  decide

/-- Per-link estimate, with q degree-two neighbors and h isolated ones. -/
theorem localBound (p : Nat) (hc : check p = true) (q h e m g : Int) (a : 0 ≤ q) (b : 0 ≤ h)
    (hand : 2*m = 36+q-h) (cap : q+h ≤ 36) (left : e ≤ 2*q)
    (right : e ≤ 36-q-h) (loss : g + 2*m*m + e = 36*m+36*q) :
    top p (q+h).toNat ≤ (p:Int)*(2*(g-e)) := by
  unfold check at hc
  have t := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).2 (q+h).toNat
    (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq] at t
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ q+h)] at t
  have id : 2*(g-e) = (q+h)*(36-(q+h)) + 4*(q*h) - 4*e := by grind
  have nn := Int.mul_nonneg a b
  apply Int.le_trans t
  apply Int.mul_le_mul_of_nonneg_left _ (by omega)
  omega

def capCost (k d : Nat) : Nat := min (17*k) ((72-k)*d-1)
def cost (k : Nat) : Int := let p := profile k
  peak p*17*36*((37-k : Nat):Int) +
    (((weights p).zip (List.range 18).reverse).map (fun p =>
        2*(peak (profile k)-p.1)*(capCost k (p.2+1) : Int))).sum

/-- A form of the sharp line-graph inequality with the leaf term retained. -/
theorem price (S E L W H J G F U T D : Int)
    (cv : 435897 = L + E) (sh : 5*L ≤ 149*W + 6*7770)
    (mo : W + H + J ≤ S)
    (cover : 2*E ≤ U) (tri : T ≤ 24*J) (sq : D ≤ 56*H)
    (line : 2*U + G ≤ 34*23310 + 56*S + F + 2*T + 2*D) :
    4568760 + 5*(G-F) + 36*H + 356*J ≤ 876*S := by omega

def floorBound (k : Nat) : Int :=
  let p : Int := profile k
  let den := 876*p-10*peak (profile k)
  (4568760*p-5*cost k+den-1)/den

theorem combine (p A C S G F : Int) (pos : 0 < p) (den : 0 < 876*p-10*A)
    (lower : 2*A*S ≤ p*(G-F)+C)
    (upper : 4568760 + 5*(G-F) ≤ 876*S) :
    (4568760*p-5*C+(876*p-10*A)-1)/(876*p-10*A) ≤ S := by
  have h := Int.mul_le_mul_of_nonneg_left upper (by omega : 0 ≤ p)
  rw [← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul den]
  grind

theorem ranges : (List.range 15).all (fun i => let p := profile (23+i)
    decide (0 < p ∧ 2*(18-p) < 23+i ∧ 10*peak p < 876*(p:Int))) = true := by decide

theorem table : ((List.range 15).map (fun i => floorBound (23+i))) =
    [5217,5224,5231,5243,5257,5277,5299,5328,5363,5405,5454,5513,5582,5664,5755] := by decide
#print axioms certificate
#print axioms localBound
#print axioms price
#print axioms combine
#print axioms table
end HullLoss827
/-!
# Erdős 827 • upper bound from signed angles on hull chords

There are 37 planar sites, no three collinear and no four concyclic.
Write k for the number of hull vertices and S for the number of unordered
pairs of distinct triples with the same circumradius and two common sites.
The argument needs no assumption about rainbow five-sets.

For d = 1,...,floor((k-1)/2), orient all k chords i → i+d counterclockwise
in cyclic hull order (indices modulo k). Let M_d count pairs of such a chord
and a strictly interior site to its right. Then

  S ≤ 11322 − ∑_d max(0, 17k+1 + M_d − (72−k)d).

Dropping M_d gives a bound in terms of k alone. In particular S ≤ 5967 for
k=37. This leaves an interval above the earlier lower bound of 5162.

## Mathematical proof of the geometric inputs

Through a fixed pair ab, triangles of one radius come in classes of size
one or two. Indeed the center lies on the perpendicular bisector with at
most two choices and no center can serve two triangles by general position.
Let s_ab be the number of doubletons. There are exactly 35−2s_ab singleton
triangles, at least one. Set b_ab = 17−s_ab and B_d = sum of b_ab on gap d.
The gap classes are disjoint as unoriented edges since 2d < k. Consequently
S + ∑ B_d ≤ 17 binom(37,2) = 11322, the input disjoint.

Measure angles in half-turns. For directed chord ab and site c off it, let
t be the principal signed turn from a−c to b−c, in (-1,1). It is nonzero.
Give this incidence score sign(t)−2t, strictly between −1 and 1.
For a doubleton the two unsigned angles have equal sine by the extended
sine rule. If the sites lie on the same side of ab, equal angles would
give concyclicity, so the angles are supplementary. If on opposite sides,
supplementary angles would give concyclicity, so they are equal. In both
cases the scores cancel. The score sum F_d for a gap is therefore strictly
less than the singleton count k+2B_d.

Compute F_d by observer c. For an interior site the positive successive
turns to consecutive hull vertices sum to 2. A d-step turn is a sum of d
consecutive turns, reduced by 2 exactly when c lies on the right. Thus
with m right-side occurrences the signed turns sum to 2d−2m, and the
signs sum to k−2m. The score is k−4d+2m.

For a hull observer i the other vertices have increasing ray directions
α_1,...,α_(k−1) in a sector of width less than 1, starting at i+1. Of
the k−2 chords avoiding i, exactly d−1 wrap past i, so signs sum to k−2d.
Summing direction differences cancels every direction except α_(k−d)−α_d
because the chords starting or ending at i were omitted.

Summed over i these remaining angles total k−2d. To see this, start with
the total hull angle k−2. Subtract the endpoint angles of all chains of
d+1 consecutive vertices closed by a chord. For d=1 the subtraction is
zero. For d≥2 each of the k polygons has angle sum d−1, while its internal
chain vertices retain their hull angles and each occurs d−1 times. The
endpoint total is k(d−1)−(d−1)(k−2)=2(d−1). Subtracting gives the claim.

The hull observers therefore contribute (k−2)(k−2d). Adding the interior
scores gives

  F_d = (k−2)(k−2d)+(37−k)(k−4d)+2M_d
      = 35k−2(72−k)d+2M_d < k+2B_d.

This is precisely the rearranged input strict below. Integer rounding gives
the extra unit in each positive charge. Lean 4.33.1 Std checks the ensuing
arithmetic and summation. The geometric derivation above is a written proof.
-/
namespace Hull827

/-- B is the sum of 17 minus the number of matched pairs on each chord
of a gap class. M counts negative turns at interior observers. -/
def charge (k d M : Nat) := 17*k+1+M - (72-k)*d

theorem oneGap (k d M B : Nat) (_hk : k ≤ 37)
    (strict : 35*k+2*M < k+2*B+2*(72-k)*d) :
    charge k d M ≤ B := by
  unfold charge
  rw [Nat.mul_assoc] at strict
  omega

def gaps (k : Nat) := (List.range ((k-1)/2)).map (·+1)
def saving (k : Nat) := ((gaps k).map (fun d => charge k d 0)).sum

theorem addGaps (k : Nat) (_hk : k ≤ 37) (B M : Nat → Nat) (ds : List Nat)
    (h : ∀ d ∈ ds, 35*k+2*M d < k+2*B d+2*(72-k)*d) :
    (ds.map (fun d => charge k d 0)).sum ≤
      (ds.map (fun d => charge k d (M d))).sum ∧
    (ds.map (fun d => charge k d (M d))).sum ≤ (ds.map B).sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have step := oneGap k d (M d) (B d) _hk (h d (by simp))
    have low : charge k d 0 ≤ charge k d (M d) := by unfold charge; omega
    obtain ⟨a,b⟩ := ih (fun i hi => h i (by simp [hi]))
    simp only [List.map_cons,List.sum_cons]
    omega

theorem upper (k S : Nat) (_hk : k ≤ 37) (B M : Nat → Nat)
    (disjoint : S + ((gaps k).map B).sum ≤ 11322)
    (strict : ∀ d ∈ gaps k, 35*k+2*M d < k+2*B d+2*(72-k)*d) :
    S + saving k ≤ 11322 ∧
    S + ((gaps k).map (fun d => charge k d (M d))).sum ≤ 11322 := by
  obtain ⟨a,b⟩ := addGaps k _hk B M (gaps k) strict
  unfold saving
  omega

theorem convex (S : Nat) (B : Nat → Nat)
    (disjoint : S + ((gaps 37).map B).sum ≤ 11322)
    (strict : ∀ d ∈ gaps 37, 1295 < 37+2*B d+70*d) : S ≤ 5967 := by
  have h := (upper 37 S (by decide) B (fun _ => 0) disjoint strict).1
  have eq : saving 37 = 5355 := by decide
  omega

example : ([10,20,30,35,36,37].map fun k => 11322-saving k) =
    [11166,10368,8466,6818,6409,5967] := by decide

#print axioms upper
#print axioms convex
end Hull827
/-!
# Erdős 827 • from planar geometry to 5,162 collisions

This file compiles on its own with Lean 4.33.1 and Std. Plane827 and
Profile827 below check the geometric algebra and loss existence. The previous
counting file follows, ending with TripleCharge.fromIncidences. The finite
construction connecting these two parts is a mathematical proof in this
comment, not a Lean term. Earlier introductions describe the scope of each
earlier stage separately.

## Statement

Take 37 distinct real planar sites, no three collinear and no four concyclic.
Suppose every five sites contain two different triples of the same circumradius.
Then there are at least 5,162 unordered pairs of equal-radius triples sharing
a side. At equality, 76 to 78 four-sets carry at least two such pairs, and
at most one carries three or more.

## Geometry

Use squared radii throughout, which preserves equality for nonnegative radii.
The field computations apply over the reals. Distinct real sites have nonzero
squared distance. Noncollinearity says precisely that the determinant in
noncol is nonzero. Subtracting the three squared distance equations gives
an invertible two-by-two system, so every triple has one center and one
squared radius (circle and unique).

For a fixed side ab and squared radius r, a center u can serve at most one
completion by NoFour. If u and v are distinct centers, the vector u+v-a-b
is perpendicular to both a-b and u-v by subtraction of distance equations.
These last two vectors are nonzero and perpendicular, so u+v=a+b (chord).
Given u there is at most one other center. Thus at most two sites complete
ab at radius r (degreeTwo).

## Construction of the inputs of TripleCharge.fromIncidences

Fix a global numbering by Fin 37. Use lexicographic ranks starting at zero
for finite choices. Enumerate each finite set once. Give unused function
arguments a default value, for example an all-false path and slot zero.

1. For each distinct squared radius attained by a triple, and each apex a,
   make a simple link on the other 36 sites. The edge bc means abc has that
   squared radius. Include empty links. The preceding argument bounds every
   degree by two. Let m count edges, q degree-two sites, and e edges joining
   sites of degrees one and two. There are 2m-2q degree-one sites, so
   2m ≤ 36+q, q ≤ m, e ≤ 2q and e ≤ 2m-2q. Thus m ≤ 36. If m=36 then
   q=36 and e=0, giving full. Otherwise lossExists supplies g for Link.

2. At this radius join a and b in the repeated-side graph exactly when
   ab has two completions. It is symmetric and loopless. Its degree at a
   equals q in the link at a. Number the t full apices first locally and
   list the remaining links in the same order as the remaining apices.
   This gives Radius.count and degrees. Make one Marked per radius.
   For each repeated side store the global four-site union as 37 membership
   bits followed by the rank of the side among its six pairs. This gives
   Marked.four. The ticket determines both triples and hence their radius,
   and entries visits each edge once. This proves unique. Conversely each
   equal-radius pair sharing a side gives exactly this ticket.

3. At each link take its line graph, numbering the m edges. A link edge
   sees at most one other edge at each endpoint. Each degree-two site
   creates exactly one line adjacency, with no duplication by simplicity.
   Thus the line degree sum is 2q. A line vertex is a leaf precisely when
   its edge has endpoint degrees one and two. This gives Model.hand and
   mixed. Concatenate the models in the order of step 2, giving fits.

4. Tag a line vertex by its global triple and the apex rank in that triple.
   These recover its radius, apex and edge, proving vUnique and vRange.
   For Incidence use the actual apex and the two ends of each edge.
   The degree bound gives noStar. Decode a valid ticket containing the
   apex on its repeated side by returning the other end of that side.
   Two adjacent edges give exactly such a ticket by step 2, proving meet.
   Three pairwise adjacent edges cannot form a star, hence form a triangle.
   Tag an ordered triangle by its four-set and the apex rank times six
   plus the permutation rank of its three ordered edges. The first two
   edges already cover all three outer sites, proving label. Decoding
   recovers the ordered edges and radius, proving tUnique.

5. The histogram counts tickets on each path by recursion on its bits.
   present replaces positive counts by one. At any subset, up sums its
   immediate predecessors, by splitting deletions according to whether the
   first bit is deleted. Thus the blank five-paths are exactly the five-sets
   containing no recorded four-set. In each, two equal-radius triples exist
   by hypothesis. They intersect, and sharing two sites would give a ticket.
   Their unique common site is the apex of two disjoint link edges. Any
   common line neighbor would join an endpoint of each, making a repeated
   side with the apex inside these five sites. So the ordered pair is free.
   Tag every free pair by its union with the apex and the bit recording
   which edge comes first lexicographically. Both orders occur, proving cover.

6. A pair counted by opposite consists of disjoint link edges with two
   distinct cross edges. The cross edges cannot meet by the degree bound,
   so the four edges form a cycle. On fixed outer sites and at a fixed
   apex there is at most one cycle across all radii. Two different cycles
   would share an edge since each uses four of six pairs. That edge and
   apex fix the radius and their union would violate the degree bound.
   Each cycle has four ordered opposite pairs. Tag by the outer four-set,
   with slot four times the apex rank among the 33 outside sites plus the
   ordered pair rank. This gives hu. Define f on the listed tagged models
   by this rule and arbitrarily elsewhere. Nonempty models are identified
   by any vertex tag, so this assignment is well-defined.

7. Write b,c,e,f for the outer sites in cyclic order. At each spoke the
   two consecutive centers are distinct by NoFour and sum to the apex plus
   the outer site. Alternating the four equations gives b+e=c+f. The
   half-turn x ↦ b+e-x exchanges b with e and c with f. Hence triangles
   bec and bef have equal radius, as do cfb and cfe (square and turn).
   The two radii need not coincide. The repeated sides be and cf differ,
   so step 2 gives two different tickets on this outer four-set, proving tw.

All inputs of TripleCharge.fromIncidences now hold. This proves the stated
necessary condition. An upper bound excluding 5,162 or more is still needed
to finish by this route.
-/
namespace Plane827
open Lean.Grind
set_option maxHeartbeats 2000000
variable {K : Type} [Field K] [IsCharP K 0]
abbrev Pt (K : Type) := K × K
def d (a b : Pt K) := (a.1-b.1)^2 + (a.2-b.2)^2
def on3 (a b c o : Pt K) (r : K) := d a o = r ∧ d b o = r ∧ d c o = r
def balanced (a b c e : Pt K) := a.1+b.1 = c.1+e.1 ∧ a.2+b.2 = c.2+e.2
theorem linear (a b c e x y : K) (det : a*e-b*c ≠ 0)
    (p : a*x+b*y=0) (q : c*x+e*y=0) : x=0 ∧ y=0 := by
  have h : (a*e-b*c)*x=0 := by grind
  have k : (a*e-b*c)*y=0 := by grind
  grind

theorem chord {a b u v : Pt K} {r : K} (ab : d a b ≠ 0) (uv : u ≠ v)
    (au : d a u = r) (bu : d b u = r) (av : d a v = r) (bv : d b v = r) :
    balanced u v a b := by
  unfold d at *
  have orth : (a.1-b.1)*(u.1-v.1)+(a.2-b.2)*(u.2-v.2)=0 := by grind
  have det : (a.1-b.1)*(u.2-v.2)-(a.2-b.2)*(u.1-v.1) ≠ 0 := by
    intro h
    have z := linear (a.1-b.1) (a.2-b.2) (-(a.2-b.2)) (a.1-b.1)
      (u.1-v.1) (u.2-v.2) (by grind) orth (by grind)
    exact uv (Prod.ext (by grind) (by grind))
  have z := linear _ _ _ _ (u.1+v.1-a.1-b.1) (u.2+v.2-a.2-b.2) det
    (by grind) (by grind)
  unfold balanced
  clear ab uv au bu av bv orth det
  grind

def noncol (a b c : Pt K) :=
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1) ≠ 0

theorem solve (a b c e f g : K) (det : a*e-b*c ≠ 0) :
    ∃ x y : K, a*x+b*y=f ∧ c*x+e*y=g := by
  refine ⟨(e*f-b*g)/(a*e-b*c), (a*g-c*f)/(a*e-b*c), ?_⟩
  grind

theorem circle {a b c : Pt K} (h : noncol a b c) :
    ∃ o r, on3 a b c o r := by
  unfold noncol at h
  obtain ⟨x,y,hx,hy⟩ := solve (2*(b.1-a.1)) (2*(b.2-a.2)) (2*(c.1-a.1)) (2*(c.2-a.2))
    (b.1^2+b.2^2-a.1^2-a.2^2) (c.1^2+c.2^2-a.1^2-a.2^2) (by grind)
  refine ⟨(x,y),d a (x,y),rfl,?_,?_⟩ <;> simp only [d] <;> grind

theorem unique {a b c u v : Pt K} {r s : K} (h : noncol a b c)
    (hu : on3 a b c u r) (hv : on3 a b c v s) : u=v ∧ r=s := by
  unfold noncol at h
  unfold on3 d at hu hv
  have z := linear _ _ _ _ (u.1-v.1) (u.2-v.2) h (by grind) (by grind)
  have eq : u=v := by
    clear h hu hv
    exact Prod.ext (by grind) (by grind)
  exact ⟨eq,by subst v; exact hu.1.symm.trans hv.1⟩

theorem threeCenters {a b u v w : Pt K} {r : K} (ab : d a b ≠ 0)
    (au : d a u = r) (bu : d b u = r) (av : d a v = r) (bv : d b v = r)
    (aw : d a w = r) (bw : d b w = r) : u=v ∨ u=w ∨ v=w := by
  by_cases h : u=v
  · exact Or.inl h
  by_cases k : u=w
  · exact Or.inr (Or.inl k)
  have p := chord ab h au bu av bv
  have q := chord ab k au bu aw bw
  unfold balanced at p q
  exact Or.inr (Or.inr (Prod.ext (by grind) (by grind)))

/-- No four concyclic, expressed with a fixed pair and two completions. -/
def NoFour (X : Pt K → Prop) : Prop :=
  ∀ ⦃a b c e o : Pt K⦄ ⦃r : K⦄, X a → X b → X c → X e →
  a ≠ b → a ≠ c → b ≠ c → a ≠ e → b ≠ e →
  on3 a b c o r → on3 a b e o r → c=e

def edge (X : Pt K → Prop) (a b c : Pt K) (r : K) :=
  X a ∧ X b ∧ X c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ o, on3 a b c o r

theorem degreeTwo {X : Pt K → Prop} (gp : NoFour X) {a b c e f : Pt K} {r : K}
    (ab : d a b ≠ 0) (p : edge X a b c r) (q : edge X a b e r) (s : edge X a b f r) :
    c=e ∨ c=f ∨ e=f := by
  obtain ⟨xa,xb,xc,h,i,j,u,hu⟩ := p
  obtain ⟨_,_,xe,_,k,l,v,hv⟩ := q
  obtain ⟨_,_,xf,_,m,n,w,hw⟩ := s
  rcases threeCenters ab hu.1 hu.2.1 hv.1 hv.2.1 hw.1 hw.2.1 with h'|h'|h'
  · subst v; exact Or.inl (gp xa xb xc xe h i j k l hu hv)
  · subst w; exact Or.inr (Or.inl (gp xa xb xc xf h i j m n hu hw))
  · subst w; exact Or.inr (Or.inr (gp xa xb xe xf h k l m n hv hw))

theorem turn {a b c e : Pt K} (h : balanced a c b e) {o : Pt K} {r : K}
    (p : on3 a c b o r) : ∃ v, on3 a c e v r := by
  refine ⟨(a.1+c.1-o.1,a.2+c.2-o.2), ?_⟩
  unfold balanced at h
  simp only [on3,d] at p ⊢
  grind

theorem reflectAt {X : Pt K → Prop} (gp : NoFour X) {a b c e u v : Pt K} {r : K}
    (ab : d a b ≠ 0) (p : edge X a b c r) (q : edge X a b e r) (ne : c ≠ e)
    (hu : on3 a b c u r) (hv : on3 a b e v r) : balanced u v a b := by
  obtain ⟨xa,xb,xc,h,i,j,_⟩ := p
  obtain ⟨_,_,xe,_,k,l,_⟩ := q
  exact chord ab (by intro eq; subst v; exact ne (gp xa xb xc xe h i j k l hu hv))
    hu.1 hu.2.1 hv.1 hv.2.1

omit [IsCharP K 0] in
theorem swapEdge {X : Pt K → Prop} {a b c : Pt K} {r : K} (p : edge X a b c r) :
    edge X a c b r := by
  obtain ⟨xa,xb,xc,h,i,j,u,hu⟩ := p
  exact ⟨xa,xc,xb,i,h,Ne.symm j,u,hu.1,hu.2.2,hu.2.1⟩

omit [IsCharP K 0] in
theorem swapOn {a b c u : Pt K} {r : K} (p : on3 a b c u r) : on3 a c b u r :=
  ⟨p.1,p.2.2,p.2.1⟩

def collision (b e c f : Pt K) := ∃ r u v, on3 b e c u r ∧ on3 b e f v r

theorem square {X : Pt K → Prop} (gp : NoFour X) {a b c e f : Pt K} {r : K}
    (ab : d a b ≠ 0) (ac : d a c ≠ 0) (ae : d a e ≠ 0) (af : d a f ≠ 0)
    (be : b ≠ e) (cf : c ≠ f) (n : noncol b e c) (m : noncol c f b)
    (p : edge X a b c r) (q : edge X a c e r) (s : edge X a e f r) (t : edge X a f b r) :
    balanced b e c f ∧ collision b e c f ∧ collision c f b e := by
  obtain ⟨u,hu⟩ := p.2.2.2.2.2.2
  obtain ⟨v,hv⟩ := q.2.2.2.2.2.2
  obtain ⟨w,hw⟩ := s.2.2.2.2.2.2
  obtain ⟨z,hz⟩ := t.2.2.2.2.2.2
  have bal : balanced b e c f := by
    have B := reflectAt gp ab p (swapEdge t) cf hu (swapOn hz)
    have C := reflectAt gp ac (swapEdge p) q be (swapOn hu) hv
    have E := reflectAt gp ae (swapEdge q) s cf (swapOn hv) hw
    have F := reflectAt gp af (swapEdge s) t (Ne.symm be) (swapOn hw) hz
    clear gp p q s t hu hv hw hz ab ac ae af be cf n m
    unfold balanced at *
    grind
  obtain ⟨i,x,hx⟩ := circle n
  obtain ⟨j,y,hy⟩ := circle m
  obtain ⟨i₂,hi₂⟩ := turn bal hx
  have rev : balanced c f b e := ⟨bal.1.symm,bal.2.symm⟩
  obtain ⟨j₂,hj₂⟩ := turn rev hy
  exact ⟨bal,⟨x,i,i₂,hx,hi₂⟩,⟨y,j,j₂,hy,hj₂⟩⟩

#print axioms degreeTwo
#print axioms unique
#print axioms square
end Plane827

namespace Profile827
/-- The nonnegative loss required to construct RadiusMoment.Link. -/
theorem lossExists (m q e : Nat) (small : m ≤ 35) (cap : 2*m ≤ 36+q)
    (left : e ≤ 2*q) (right : e + 2*q ≤ 2*m) :
    ∃ g : Nat, g + 2*m*m + e = 36*m+36*q := by
  have a := Nat.mul_le_mul_right m cap
  rw [Nat.add_mul, Nat.mul_comm q m] at a
  have b : m*q + e ≤ 36*q := by
    by_cases h : m ≤ 34
    · have h' := Nat.mul_le_mul_right q h
      omega
    · have h' : m = 35 := by omega
      subst m
      omega
  exact ⟨36*m+36*q-(2*m*m+e),by omega⟩
#print axioms lossExists
end Profile827
/-!
# Erdős 827 • counting three collisions on four sites

Run with Lean 4.33.1 and Std. The final theorem is TripleCharge.fromIncidences.
Earlier stages and their original bounds are included below.

Use the same incidence inputs as LinkSlots.fromSquares. Write S for the number
of collision records, and W, H, J for the numbers of four-site sets supporting
at least one, two, three records respectively. Then S ≥ 5162. Equality forces
76 ≤ H ≤ 78 and J ≤ 1. This does not require the optional Restricted condition.

A triangle of link edges has three separate meeting sites because a site
cannot belong to three link edges. Its three pairwise collisions therefore
give distinct records on the same four sites. This reduces the ordered
triangle allowance to 24 J, while opposite pairs still cost at most 132 H.
Combine W + H + J ≤ S with two bounds on the total loss, keeping track of
the integer number of radii with Q ≥ 998.

This conditional counting theorem leaves construction of the incidence
data from planar points and exclusion of larger counts open.
-/
/-!
# Erdős 827 • four-cycles and repeated four-point sets

Entry point: LinkSlots.fromSquares at the end of this file, Lean 4.33.1 Std.
The earlier theorems are included so the file compiles on its own.

Conditional conclusion. For 37 sites, write S for the number of unordered
pairs of equal-radius triangles sharing a side, and H for the number of
four-point sets that carry at least two such pairs. Under the incidence
hypotheses of fromSquares the count S is at least 5147. If S ≤ 5150 then
67 ≤ H ≤ 77. With Restricted, S is at least 5149. No assumption of positive
H is needed. This is a necessary condition, not a proof of n 5 ≤ 37.

## How to supply the two new hypotheses

D counts ordered pairs of distinct nonadjacent line-graph vertices with
two common neighbors. The proposed geometric interpretation is as follows.

* In a simple link of maximum degree two, each such pair is a pair of
  opposite edges of a four-cycle. Each four-cycle supplies four ordered
  pairs. At a fixed apex and on a fixed outer four-set at most one such
  cycle is possible over all radii. Two different cyclic orders would
  share an edge. Its triangle with the apex fixes the radius, and a
  maximum-degree-two link cannot contain their union.
* There are 33 possible apices outside a given four-set. Tag a pair by
  its outer four-set, the rank of the apex among these 33 choices, and
  the rank of the ordered pair among the four possibilities. Together
  the two ranks fit in Fin 132. Proving uniqueness gives hu.
* For outer vertices b₁,...,b₄ in cyclic order let cᵢ be the circumcenter
  of the triangle with apex a and side bᵢ bᵢ₊₁. The equal-radius centers
  at a common chord are distinct by general position and reflected in
  the chord. Thus cᵢ₋₁ + cᵢ = a + bᵢ. Alternating these identities gives
  b₁ + b₃ = b₂ + b₄. Half-turn symmetry gives equal circumradii for
  the two triangles on each diagonal. These are two different records
  on the outer four-set. Proving their presence in the labels gives tw.

This geometric argument is on paper. The code checks the implication from
the incidence data, including hu and tw, and does not construct the labels
or establish their geometric correctness.

## Checked counting argument

With c the common-neighbor count and δ the diagonal indicator, sharpPoint
charges 2c instead of c to the ordered pair. It adds two units for an
opposite pair and doubles the triangular correction. Summing, using
5e ≤ g on each link, and combining with the previous shadow estimate gives

    4568760 + 5G + 476H ≤ 896S
    4568760 + 4G ≤ 876S + 964H

Here G is total link loss. The two inequalities constrain H in opposite
directions. The lemma cutoff combines both with the radius estimates.
-/
/-!
# Erdős 827 • deriving the link estimate from incidence data

The entry point is LinkSlots.fromIncidences at the end of the file.
The development uses Lean 4.33.1 and Std.
This is a conditional counting result. It does not construct the required
incidences from points in the plane, or prove the five-point theorem.

## Counting overlap

Write S for the number of records and W for the number of distinct
four-sets carrying at least one record. Put R = S − W. The proof gives
2S ≥ 10223 + R. Under Restricted it also gives 100S ≥ 511301 + 49R.
For example R ≥ 10 forces S ≥ 5117, or S ≥ 5118 under Restricted.
These are conditional statements. No positive lower bound on R is assumed.

A four-set is charged for ordered line-graph triangles as soon as it has
two distinct records. Write H for the number of these four-sets.
The weaker inequality W + H ≤ S is enough to absorb the charge 24H.
The proof does not need equality of all four circumradii.

## One link

Fix an apex and radius. Each triangle at this apex and radius gives an
edge between its other two sites. Take the line graph, whose n vertices
are these edges, with adjacency when they meet. Its maximum degree is
two. In the intended construction its degree sum is 2q, since each
degree-two site of the original link produces one adjacency. Its leaves
correspond to the e original edges with endpoint degrees one and two.
These two identifications are fields hand and mixed of Model.

U counts ordered pairs of distinct nonadjacent line-graph vertices with
no common neighbor. T counts ordered triples forming a triangle in the
line graph. Summing the pointwise bound on U and using that the sum of
the squares of degrees is twice the degree sum minus the number of leaves
gives 2U + 6q + 2n ≤ 2n² + e + T. Substitution of the loss definition gives
2U + g ≤ 34n + 30q + T. Theorems aggregate and fromLines sum this over
all links, including full links. The proof uses ordered pairs throughout.

## What remains to apply fromIncidences

Besides the labelled graphs, uniqueness and model compatibility, supply
three kinds of geometric data. Each path is a subset of the 37 sites.

1. Give each line-graph vertex a distinct triple and apex-position label
   (vRange and vUnique). There are three possible positions per triple.
2. Cover both order labels of every five-set with no bad four-subset by
   eligible ordered pairs (cover). The intended map takes their union
   with the apex. A cross edge would already produce a bad four-subset.
3. Give each ordered line-graph triangle its four-set and one of 24
   order labels, without repetition (tUnique). Supply Incidence for each
   link. It records that each link edge has at most two endpoints, no
   three distinct link edges have a common endpoint, and an adjacency
   gives a recorded collision with the correct shared endpoint and union.
   The lemma triangleWitness then produces two different records on
   the same four-set. This proves the former tRange condition.

The proofs check the cardinality consequences of these explicit data.
They do not verify that those assignments exist for every configuration.
The 5114 conclusion also assumes Restricted. The 5112 conclusion does not.
-/
/-!
# Erdős 827 • counting collisions from labelled graph edges

The intermediate theorem Collision37.fromEdges combines the shadow count, graph
moment inequality and numerical bounds. Search for "namespace Collision37"
to find the new construction. Tested with Lean 4.33.1 and Std.

For each radius, label every edge of its repeated-edge graph by a four-site
subset and a slot in Fin 6. The subset is encoded by a 37-bit path in
the Boolean cube. The intended label is the union of the two triangles,
and the slot identifies their shared edge among the six pairs in that
union, using one global ordering of sites. Graph vertex numbers may be
local to a radius, but labels must use the same ordering across radii.

Marked.entries visits only i < j. The oriented identity and transposition
of the double sum prove that the degree total counts every record twice.
Ticket.hist partitions the records recursively by bit. Its mass is the
list length. When records are distinct, a fixed path admits at most six
records. Thus the four-set weights satisfy the input bound of Cube.count.

Scope. The handshake identity needs no assumption of unique labels.
The final geometric application still needs the actual links, graphs,
and labels. It must prove uniqueness of the records and the link estimate.
In the intended labelling, two identical records specify the same union
and common edge, hence the same two triangles and the same circumradius.
This geometric interpretation is not formalized here. The 5114 conclusion
also needs Restricted. The full five-point theorem remains open in this file.
-/
/-!
# Erdős 827 • overlap counting on the Boolean lattice

Each path through a Cube n chooses a subset of n labelled sites. The left
branch omits a site, the right branch includes it. The integer at a leaf
is the weight of the chosen subset. layer k c says that only k-subsets
may carry nonzero weights and those weights lie between 1 and c.

For any family of four-subsets of 37 sites, let W be the size of the
family and L the number of five-subsets containing at least one member.
Cube.shadow proves 5L ≤ 149W + 46620. No geometry is assumed in this lemma.

For the indicator x, x.up sums the weights of immediate subsets and x.down
sums the weights of immediate supersets. The balance identity relates their
sums of squares. A pair of different four-sets in a common five-set also
shares one triple. The remaining diagonal terms contribute (33 − 4)W.
The proof uses the recursive forms of both operators. It never needs to
enumerate all families. At a triple the number a of extensions satisfies
a² + 6 ≥ 5a. At a five-set the number b of members satisfies
b² + 5·1[b>0] ≤ 6b. Combining these estimates yields the shadow bound.

Cube.count takes a weight between 0 and 6 on each four-set. In the intended
application it counts unordered pairs of its four triangles with equal
circumradius. A positive weight means a bad four-set. Weight at least two
marks a four-set eligible for the triangle correction. The function missed counts
five-sets that contain no bad four-set. The proof also gives the exact
partition of the 435897 five-sets and the correction for multiple records.

Checked with Lean 4.33.1 and Std. Based on the counting argument in
Left to Solve notes 2486986 and 2491129.
-/
namespace Shadow37
set_option maxHeartbeats 3000000
inductive Cube : Nat → Type where
  | leaf : Int → Cube 0
  | fork {n : Nat} : Cube n → Cube n → Cube (n+1)
namespace Cube
variable {n : Nat}
def add {n : Nat} : Cube n → Cube n → Cube n
  | leaf a, leaf b => leaf (a+b)
  | fork a b, fork c d => fork (add a c) (add b d)
def up {n : Nat} : Cube n → Cube n
  | leaf _ => leaf 0
  | fork a b => fork a.up (add a b.up)
def down {n : Nat} : Cube n → Cube n
  | leaf _ => leaf 0
  | fork a b => fork (add a.down b) b.down
def mass {n : Nat} : Cube n → Int
  | leaf x => x
  | fork a b => a.mass + b.mass
def dot {n : Nat} : Cube n → Cube n → Int
  | leaf x, leaf y => x*y
  | fork a b, fork c d => dot a c + dot b d
def support {n : Nat} : Cube n → Int
  | leaf x => if x = 0 then 0 else 1
  | fork a b => a.support + b.support
def layer {n : Nat} : Cube n → Int → Int → Prop
  | leaf x, k, c => x = 0 ∨ (k = 0 ∧ 0 < x ∧ x ≤ c)
  | fork a b, k, c => a.layer k c ∧ b.layer (k-1) c
theorem massAdd (x y : Cube n) : (add x y).mass = x.mass + y.mass := by
  induction x with
  | leaf => cases y; simp [add,mass]
  | fork a b ia ib => cases y; simp only [add,mass,ia,ib]; omega
theorem comm (x y : Cube n) : dot x y = dot y x := by
  induction x with
  | leaf => cases y; simp [dot,Int.mul_comm]
  | fork a b ia ib => cases y; simp only [dot,ia,ib]
theorem linear (x y z : Cube n) : dot (add x y) z = dot x z + dot y z := by
  induction x with
  | leaf => cases y; cases z; simp [add,dot,Int.add_mul]
  | fork a b ia ib => cases y; cases z; simp only [add,dot,ia,ib]; omega
theorem right (x y z : Cube n) : dot x (add y z) = dot x y + dot x z := by
  rw [comm, linear, comm y x, comm z x]
theorem adjoint (x y : Cube n) : dot x.up y = dot x y.down := by
  induction x with
  | leaf => cases y; simp [up,down,dot]
  | fork a b ia ib =>
    cases y
    simp only [up,down,dot,linear,right,ia,ib]
    omega
theorem balance (x : Cube n) (k c : Int) (h : x.layer k c) :
    x.up.mass = (n-2*k)*x.mass + k*x.mass ∧ x.down.mass = k*x.mass ∧
    dot x.up x.up = dot x.down x.down + (n-2*k)*dot x x := by
  induction x generalizing k with
  | leaf v =>
    simp only [layer] at h
    rcases h with hv | ⟨hk,_⟩
    · simp [hv,up,down,mass,dot]
    · simp [hk,up,down,mass,dot]
  | fork a b ia ib =>
    simp only [layer] at h
    obtain ⟨a1,a2,a3⟩ := ia k h.1
    obtain ⟨b1,b2,b3⟩ := ib (k-1) h.2
    have cross : dot a b.up = dot a.down b := by rw [comm, adjoint, comm]
    simp only [up,down,mass,massAdd,dot,linear,right]
    rw [cross, comm b.up a, cross, comm b a.down]
    grind
theorem negative (x : Cube n) (k c d : Int) (h : x.layer k c) (neg : k < 0) :
    x.layer k d := by
  induction x generalizing k with
  | leaf => simp only [layer] at *; omega
  | fork a b ia ib =>
    simp only [layer] at *
    exact ⟨ia k h.1 neg, ib (k-1) h.2 (by omega)⟩
theorem layerAdd (x y : Cube n) (k c d : Int) (hx : x.layer k c) (hy : y.layer k d)
    (hc : 0 ≤ c) (hd : 0 ≤ d) : (add x y).layer k (c+d) := by
  induction x generalizing k with
  | leaf => cases y; simp only [layer,add] at *; omega
  | fork a b ia ib =>
    cases y
    simp only [layer,add] at *
    exact ⟨ia _ k hx.1 hy.1, ib _ (k-1) hx.2 hy.2⟩
theorem weaken (x : Cube n) (k c d : Int) (h : x.layer k c) (le : c ≤ d) :
    x.layer k d := by
  induction x generalizing k with
  | leaf => simp only [layer] at *; omega
  | fork a b ia ib =>
    simp only [layer] at *
    exact ⟨ia k h.1, ib (k-1) h.2⟩
theorem liftLayer (x : Cube n) (k : Int) (h : x.layer k 1) :
    x.up.layer (k+1) (k+1) ∧ x.down.layer (k-1) n := by
  induction x generalizing k with
  | leaf => simp [up,down,layer]
  | fork a b ia ib =>
    simp only [layer] at h
    obtain ⟨ua,da⟩ := ia k h.1
    obtain ⟨ub,db⟩ := ib (k-1) h.2
    rw [Int.sub_add_cancel] at ub
    simp only [up,down,layer,Int.add_sub_cancel]
    refine ⟨⟨ua,?_⟩,?_, ?_⟩
    · by_cases hk : 0 ≤ k
      · rw [Int.add_comm k 1]; exact layerAdd _ _ _ _ _ h.1 ub (by omega) hk
      · have hk : k < 0 := by omega
        exact negative _ _ _ _ (layerAdd _ _ _ _ _ h.1 (negative _ _ _ 0 ub hk)
          (by omega) (by omega)) hk
    · exact weaken _ _ _ _ (layerAdd _ _ _ _ _ da h.2 (by omega) (by omega)) (by omega)
    · exact weaken _ _ _ _ db (by omega)

def slots : Nat → Int → Int
  | 0, k => if k = 0 then 1 else 0
  | n+1, k => if k < 0 then 0 else slots n k + slots n (k-1)

theorem pascal (k : Int) : slots (n+1) k = slots n k + slots n (k-1) := by
  by_cases hk : k < 0
  · have vanish (j : Int) (hj : j < 0) : slots n j = 0 := by
      cases n <;> rw [slots] <;> split <;> omega
    rw [slots, if_pos hk, vanish k hk, vanish (k-1) (by omega), Int.add_zero]
  · rw [slots, if_neg hk]

theorem indicator (x : Cube n) (k : Int) (h : x.layer k 1) :
    dot x x = x.mass ∧ 0 ≤ x.mass := by
  induction x generalizing k with
  | leaf a =>
    simp only [layer, dot, mass] at *
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> decide
  | fork a b ia ib =>
    simp only [layer, dot, mass] at *
    have := ia k h.1
    have := ib (k-1) h.2
    omega

theorem upper (x : Cube n) (k : Int) (h : x.layer k 5) :
    dot x x + 5*x.support ≤ 6*x.mass ∧ 0 ≤ x.support := by
  induction x generalizing k with
  | leaf a =>
    simp only [layer, dot, mass, support] at *
    have values : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
    rcases values with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  | fork a b ia ib =>
    simp only [layer, dot, mass, support] at *
    have := ia k h.1
    have := ib (k-1) h.2
    omega

theorem lower (x : Cube n) (k c : Int) (h : x.layer k c) :
    5*x.mass ≤ dot x x + 6*slots n k := by
  induction x generalizing k with
  | leaf a =>
    simp only [layer, dot, mass, slots] at *
    rcases h with rfl | ⟨rfl,_⟩
    · split <;> decide
    simp only [if_true]
    by_cases small : a ≤ 2
    · have h := Int.mul_nonneg (show 0 ≤ 2-a by omega) (show 0 ≤ 3-a by omega)
      grind
    · have h := Int.mul_nonneg (show 0 ≤ a-2 by omega) (show 0 ≤ a-3 by omega)
      grind
  | fork a b ia ib =>
    simp only [layer, dot, mass] at *
    rw [pascal]
    have := ia k h.1
    have := ib (k-1) h.2
    omega

set_option maxRecDepth 8192 in
theorem triples : slots 37 3 = 7770 := by decide +kernel

theorem shadow (x : Cube 37) (h : x.layer 4 1) :
    5*x.up.support.toNat ≤ 149*x.mass.toNat + 6*7770 := by
  obtain ⟨hu,hd⟩ := liftLayer x 4 h
  have bal := balance x 4 1 h
  have I := indicator x 4 h
  have U := upper x.up 5 hu
  have D := lower x.down 3 37 hd
  rw [triples] at D
  omega
end Cube
end Shadow37
#print axioms Shadow37.Cube.shadow

namespace Shadow37.Cube
variable {n : Nat}

def present {n : Nat} : Cube n → Cube n
  | leaf a => leaf (if a = 0 then 0 else 1)
  | fork a b => fork a.present b.present

def multi {n : Nat} : Cube n → Int
  | leaf a => if 2 ≤ a then 1 else 0
  | fork a b => a.multi + b.multi

theorem witnesses (x : Cube n) (k : Int) (h : x.layer k 6) :
    x.present.layer k 1 ∧ 0 ≤ x.multi ∧
    x.present.mass + x.multi ≤ x.mass := by
  induction x generalizing k with
  | leaf a =>
    simp only [layer, present, multi, mass] at *
    split <;> split <;> omega
  | fork a b ia ib =>
    simp only [layer,present,multi,mass] at *
    obtain ⟨ha,na,la⟩ := ia k h.1
    obtain ⟨hb,nb,lb⟩ := ib (k-1) h.2
    exact ⟨⟨ha,hb⟩,by omega,by omega⟩

def empty {n : Nat} : Cube n → Int → Int
  | leaf a, k => if k = 0 ∧ a = 0 then 1 else 0
  | fork a b, k => a.empty k + b.empty (k-1)

theorem partition (x : Cube n) (k c : Int) (h : x.layer k c) :
    0 ≤ x.empty k ∧ x.support + x.empty k = slots n k := by
  induction x generalizing k with
  | leaf a =>
    simp only [layer, empty, support, slots] at *
    by_cases hk : k = 0 <;> by_cases ha : a = 0 <;> simp [hk,ha] <;> omega
  | fork a b ia ib =>
    simp only [layer,empty,support] at *
    have := ia k h.1
    have := ib (k-1) h.2
    rw [pascal]
    omega

set_option maxRecDepth 8192 in
theorem fives : slots 37 5 = 435897 := by decide +kernel

def missed (x : Cube 37) := (x.present.up.empty 5).toNat


theorem count (x : Cube 37) (h : x.layer 4 6) :
    435897 = x.present.up.support.toNat + x.missed ∧
    5*x.present.up.support.toNat ≤ 149*x.present.mass.toNat + 6*7770 ∧
    x.present.mass.toNat + x.multi.toNat ≤ x.mass.toNat := by
  obtain ⟨hp, hn, hw⟩ := witnesses x 4 h
  have hi := indicator x.present 4 hp
  have hu := (liftLayer x.present 4 hp).1
  have hp5 := partition x.present.up 5 5 hu
  rw [fives] at hp5
  have hpos := (upper x.present.up 5 hu).2
  unfold missed
  exact ⟨by omega, shadow x.present hp, by omega⟩
end Shadow37.Cube
#print axioms Shadow37.Cube.count
/-!
# Graph proof used by fromFourSets

Lean 4.33.1 with Std. No external graph inequality is assumed.

* Graph37.Graph.moment proves de Caen's degree bound for any simple graph
  on 37 labelled vertices. See D. de Caen, Discrete Mathematics 185 (1998),
  245–248, DOI 10.1016/S0012-365X(97)00213-6.
* RadiusMoment.baseline gives S ≥ 5112 from the graph data and the five
  incidence estimates at the theorem statement.
* RadiusMoment.finish gives S ≥ 5114 with the extra Restricted hypothesis.
  Neither theorem establishes the existence of five points with distinct
  circumradii. Constructing the input data from geometry remains separate.

## The graph calculation

Let a be the zero-diagonal symmetric adjacency matrix, d its row sums,
Q the sum of degrees and Z the sum of their squares. For distinct i,j put
R(i,j) = 1260 a(i,j) − 36(d(i)+d(j)) + Q. Put R(i,i) = 0.
The asymmetric polynomial F groups the terms so that its row sum is simple.
The pair lemma uses F(i,j)+F(j,i) = 2 R(i,j)² off the diagonal.
Thus the sum of F is nonnegative. By row summation it is also
1260 (1260 Q + Q² − 72 Z). All operations use exact integers.

## Interpreting the inputs

For one fixed radius and apex a, join b to c if abc has that circumradius.
Write m for the link's edge count, q for its number of degree-two vertices,
and e for its number of edges joining vertices of different positive degrees.
The equation defg defines the loss g. Full links have m = q = 36 and g = 0.
A Radius stores t full links implicitly and the 37 − t remaining links.

Join two sites in the repeated-edge graph if exactly two triangles of this
radius use their common edge. This is symmetric and its degrees are the q's.
Number the full sites first. The field degrees records this correspondence.
The additional hypothesis Restricted requires at most 34 full sites and
q ≥ t at every nonfull site. Neither is required by baseline.

Include each realized radius once. S counts unordered equal-radius triangle
pairs sharing an edge. W counts four-sets with a repeated radius and H counts
those with at least two records. L counts five-sets containing a bad four-set
and E counts the remaining five-sets. The geometric counts that motivate the
five premises are discussed in team notes 2486986 and 2491129.

The baseline proof splits radii at Q = 900 and sums two linear bounds.
The stronger proof splits at Q = 1010. A and B sum Q and G over that upper
group, C and D over the rest. G is the sum of the link losses at a radius.
-/
namespace Graph37
abbrev V := Fin 37
def sum (f : V → Int) : Int := ((List.finRange 37).map f).sum

theorem linear (a b c : Int) (f g : V → Int) :
    sum (fun i => a*f i + b*g i + c) = a*sum f + b*sum g + 37*c := by
  have aux (l : List V) :
      (l.map (fun i => a*f i + b*g i + c)).sum =
      a*(l.map f).sum + b*(l.map g).sum + (l.length : Int)*c := by
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add,
        Int.natCast_one] at *
      grind
  simpa [sum] using aux (List.finRange 37)

theorem plus (f g : V → Int) : sum (fun i => f i + g i) = sum f + sum g := by
  simpa using linear 1 1 0 f g

theorem nonneg (f : V → Int) (h : ∀ i, 0 ≤ f i) : 0 ≤ sum f := by
  unfold sum
  induction List.finRange 37 with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.sum_cons]; exact Int.add_nonneg (h i) ih

theorem swap (F : V → V → Int) :
    sum (fun i => sum (F i)) = sum (fun j => sum (fun i => F i j)) := by
  have aux (l : List V) :
      (l.map (fun i => sum (F i))).sum = sum (fun j => (l.map (fun i => F i j)).sum) := by
    induction l with
    | nil => simpa [sum] using (linear 0 0 0 (fun _ => 0) (fun _ => 0)).symm
    | cons i l ih => simp only [List.map_cons, List.sum_cons, plus, ih]
  exact aux (List.finRange 37)

theorem diag (f : V → Int) (c : Int) (i : V) :
    sum (fun j => if i = j then f j - c else f j) = sum f - c := by
  have aux (l : List V) (hn : l.Nodup) :
      (l.map (fun j => if i = j then f j - c else f j)).sum =
      (l.map f).sum - (if i ∈ l then c else 0) := by
    induction l with
    | nil => simp
    | cons x l ih =>
      obtain ⟨hx,hl⟩ := List.nodup_cons.mp hn
      simp only [List.map_cons, List.sum_cons, ih hl, List.mem_cons]
      by_cases h : i = x
      · subst x; simp [hx]; omega
      · simp [h]; omega
  simpa [sum] using aux (List.finRange 37) (List.nodup_finRange 37)

structure Graph where
  edge : V → V → Int
  binary : ∀ i j, edge i j = 0 ∨ edge i j = 1
  symm : ∀ i j, edge i j = edge j i
  loopless : ∀ i, edge i i = 0

namespace Graph
def d (g : Graph) (i : V) := sum (g.edge i)
def Q (g : Graph) := sum g.d
def Z (g : Graph) := sum (fun i => g.d i * g.d i)

def part (x y a q : Int) :=
  (1260*1260-4*1260*36*x+2*1260*q)*a + (2592*x)*y +
    (2592*(x*x)-144*q*x+q*q)

def F (g : Graph) (i j : V) :=
  let v := part (g.d i) (g.d j) (g.edge i j) g.Q
  if i = j then v - (72*g.d i-g.Q)*(72*g.d i-g.Q) else v

theorem row (g : Graph) (i : V) :
    sum (g.F i) = (1260*1260-72*g.Q)*g.d i + (-90720)*(g.d i*g.d i) + 36*(g.Q*g.Q) := by
  unfold F part
  dsimp only
  rw [diag, linear]
  unfold Q d
  grind

theorem pair (g : Graph) (i j : V) : 0 ≤ g.F i j + g.F j i := by
  by_cases h : i = j
  · subst j
    simp [F, part, g.loopless]
    grind
  · have eq : g.F i j + g.F j i =
        2*((1260*g.edge i j-36*(g.d i+g.d j)+g.Q) *
           (1260*g.edge i j-36*(g.d i+g.d j)+g.Q)) := by
      simp only [F, part, if_neg h, if_neg (Ne.symm h), g.symm j i]
      rcases g.binary i j with ht | ht <;> grind
    rw [eq]
    generalize (1260*g.edge i j-36*(g.d i+g.d j)+g.Q) = x
    have hh : 0 ≤ x*x := by
      by_cases h : 0 ≤ x
      · exact Int.mul_nonneg h h
      · have h' := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
        grind
    omega

theorem moment (g : Graph) : 72*g.Z ≤ 1260*g.Q + g.Q*g.Q := by
  have p := nonneg (fun i => sum (fun j => g.F i j + g.F j i))
    (fun i => nonneg _ (g.pair i))
  simp only [plus] at p
  rw [← swap g.F] at p
  have r : sum (fun i => sum (g.F i)) =
      (1260*1260-72*g.Q)*g.Q + (-90720)*g.Z + 37*(36*(g.Q*g.Q)) := by
    simp only [row]
    exact linear _ _ _ g.d (fun i => g.d i*g.d i)
  rw [r] at p
  grind
end Graph
end Graph37
#print axioms Graph37.Graph.moment
namespace RadiusMoment
set_option maxHeartbeats 4000000

theorem localLoss (m q e g : Nat) (small : m ≤ 35)
    (cap : 2*m ≤ 36+q) (deg : q ≤ m) (left : e ≤ 2*q)
    (right : e + 2*q ≤ 2*m) (defg : g + 2*m*m + e = 36*m+36*q) :
    16*q ≤ 17*g ∧ (1 ≤ q → 30 ≤ g) ∧ 180*q ≤ 12*g + 5*(q*q) := by
  have h : 2*m-36 ≤ q := by omega
  have sq := Nat.mul_le_mul h h
  have values : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨
      m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 ∨ m = 17 ∨ m = 18 ∨ m = 19 ∨
      m = 20 ∨ m = 21 ∨ m = 22 ∨ m = 23 ∨ m = 24 ∨ m = 25 ∨ m = 26 ∨ m = 27 ∨ m = 28 ∨ m = 29 ∨
      m = 30 ∨ m = 31 ∨ m = 32 ∨ m = 33 ∨ m = 34 ∨ m = 35 := by omega
  rcases values with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

structure Link where
  m : Nat
  q : Nat
  e : Nat
  g : Nat
  small : m ≤ 35
  cap : 2*m ≤ 36+q
  deg : q ≤ m
  left : e ≤ 2*q
  right : e + 2*q ≤ 2*m
  defg : g + 2*m*m + e = 36*m+36*q

def total {α : Type} (f : α → Nat) (xs : List α) := (xs.map f).sum

def sq (x : Link) := x.q*x.q

theorem sumLinks (t : Nat) (xs : List Link) (h : ∀ x ∈ xs, t ≤ x.q) :
    total Link.q xs ≤ 36*xs.length ∧
    16*total Link.q xs ≤ 17*total Link.g xs ∧
    (1 ≤ t → 30*xs.length ≤ total Link.g xs) ∧
    180*total Link.q xs ≤ 12*total Link.g xs + 5*total sq xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have hx := h x (by simp)
    have hr := ih (fun y hy => h y (by simp [hy]))
    have hl := localLoss x.m x.q x.e x.g x.small x.cap x.deg x.left x.right x.defg
    have hm := x.small
    have hd := x.deg
    simp only [total, List.map_cons, List.sum_cons, List.length_cons] at hr ⊢
    unfold sq at *
    omega

structure Radius where
  t : Nat
  links : List Link
  count : links.length + t = 37

  graph : Graph37.Graph
  degrees : (List.finRange 37).map graph.d =
    List.replicate t (36 : Int) ++ links.map (fun x => (x.q : Int))

namespace Radius
private theorem copies (n : Nat) (v : Int) :
    (List.replicate n v).sum = (n : Int)*v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.sum_cons, ih]
    grind

private theorem toIntSum (l : List Link) (f : Link → Nat) :
    (l.map (fun x => (f x : Int))).sum = (total f l : Int) := by
  induction l with
  | nil => simp [total]
  | cons x l ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Int.natCast_add]

theorem moment (r : Radius) : 72*(1296*r.t + total sq r.links) ≤
    1260*(36*r.t + total Link.q r.links) +
      (36*r.t + total Link.q r.links)*(36*r.t + total Link.q r.links) := by
  have q : r.graph.Q = ((36*r.t + total Link.q r.links : Nat) : Int) := by
    unfold Graph37.Graph.Q Graph37.sum
    rw [r.degrees, List.sum_append, copies, toIntSum r.links Link.q]
    grind
  have z : r.graph.Z = ((1296*r.t + total sq r.links : Nat) : Int) := by
    have d := congrArg (List.map (fun x : Int => x*x)) r.degrees
    simp only [List.map_append, List.map_map, List.map_replicate, Function.comp_def] at d
    unfold Graph37.Graph.Z Graph37.sum
    rw [d, List.sum_append, copies]
    have a := toIntSum r.links sq
    simp only [sq, Int.natCast_mul] at a
    rw [a]
    grind
  have m := r.graph.moment
  rw [q,z] at m
  apply Int.ofNat_le.mp
  simp only [Int.natCast_add, Int.natCast_mul] at m ⊢
  exact m
def Q (r : Radius) := 36*r.t + total Link.q r.links
def G (r : Radius) := total Link.g r.links

def Restricted (r : Radius) := r.t ≤ 34 ∧ ∀ x ∈ r.links, r.t ≤ x.q

theorem basic (r : Radius) :
    r.Q ≤ 1332 ∧ 6660*r.Q ≤ 864*r.G + 5*(r.Q*r.Q) := by
  have hs := sumLinks 0 r.links (fun x _ => Nat.zero_le _)
  have hc := r.count
  have hm := r.moment
  unfold Q G
  omega

def flag (r : Radius) := if 900 ≤ r.Q then 1 else 0

theorem rounded (r : Radius) :
    6660*r.flag ≤ r.G + 5*r.Q ∧ 12*r.Q ≤ 5*r.G + 15984*r.flag := by
  obtain ⟨cap, curve⟩ := r.basic
  have prod : r.Q*(1332-r.Q) + r.Q*r.Q = 1332*r.Q := by
    rw [← Nat.mul_add, Nat.sub_add_cancel cap, Nat.mul_comm]
  unfold flag
  split
  · have := Nat.mul_le_mul_right (1332-r.Q) (show 900 ≤ r.Q by omega)
    omega
  · have := Nat.mul_le_mul_left r.Q (show 432 ≤ 1332-r.Q by omega)
    omega

theorem curve (r : Radius) (hr : r.Restricted) :
    r.Q ≤ 1332 ∧ 6660*r.Q ≤ 864*r.G + 5*(r.Q*r.Q) ∧ (1010 ≤ r.Q → 90 ≤ r.G) := by
  have hs := sumLinks r.t r.links hr.2
  have hc := r.count
  have ht := hr.1
  have hm := r.moment
  unfold Q G
  omega

theorem cost (r : Radius) :
    (1010 ≤ r.Q → 584*(1332-r.Q) ≤ 100*r.G) ∧
    (r.Q < 1010 → 185*r.Q ≤ 100*r.G ∧ (1880 ≤ r.G ∨ 21*r.Q ≤ 10*r.G)) := by
  obtain ⟨cap, curve⟩ := r.basic
  have prod : r.Q*(1332-r.Q) + r.Q*r.Q = 1332*r.Q := by
    rw [← Nat.mul_add, Nat.sub_add_cancel cap, Nat.mul_comm]
  constructor
  · intro h
    have := Nat.mul_le_mul_right (1332-r.Q) h
    omega
  · intro h
    have := Nat.mul_le_mul_left r.Q (show 322 ≤ 1332-r.Q by omega)
    constructor
    · omega
    by_cases v : r.Q ≤ 960
    · have := Nat.mul_le_mul_left r.Q (show 372 ≤ 1332-r.Q by omega)
      omega
    have step := Nat.mul_le_mul_left (1010-r.Q) (show 960 ≤ r.Q by omega)
    rw [Nat.sub_mul, Nat.sub_mul] at step
    have lim := Nat.mul_le_mul_right r.Q (show r.Q ≤ 1010 by omega)
    omega

def heavy (r : Radius) := if 1010 ≤ r.Q then 1 else 0
def A (r : Radius) := if 1010 ≤ r.Q then r.Q else 0
def B (r : Radius) := if 1010 ≤ r.Q then r.G else 0
def C (r : Radius) := if 1010 ≤ r.Q then 0 else r.Q
def D (r : Radius) := if 1010 ≤ r.Q then 0 else r.G

theorem budget (r : Radius) (hr : r.Restricted) :
    r.Q = r.A+r.C ∧ r.G = r.B+r.D ∧ r.A ≤ 1332*r.heavy ∧
    90*r.heavy ≤ r.B ∧ 777888*r.heavy ≤ 100*r.B+584*r.A ∧
    185*r.C ≤ 100*r.D ∧ (1880 ≤ r.D ∨ 21*r.C ≤ 10*r.D) := by
  have hc := r.curve hr
  have hl := r.cost
  unfold A B C D heavy
  by_cases a : 1010 ≤ r.Q <;> simp only [a, if_true, if_false] <;> omega
end Radius

open Radius
theorem sumRounded (rs : List Radius) :
    6660*total flag rs ≤ total G rs + 5*total Q rs ∧
    12*total Q rs ≤ 5*total G rs + 15984*total flag rs := by
  induction rs with
  | nil => simp [total]
  | cons r rs ih =>
    have h := r.rounded
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem baseline (rs : List Radius) (S L E W H : Nat)
    (pairCount : total Q rs = 2*S)
    (cover : 435897 ≤ L+E) (shadow : 5*L ≤ 149*W+6*7770)
    (mono : W+H ≤ S)
    (links : 4*E+total G rs ≤ 34*(3*7770)+60*S+24*H) : 5112 ≤ S ∧ 10223 + (S-W) ≤ 2*S := by
  have h := sumRounded rs
  by_cases k : 8 ≤ total flag rs <;> omega

theorem sumRadii (rs : List Radius) (hr : ∀ r ∈ rs, Restricted r) :
    total Q rs = total A rs + total C rs ∧
    total G rs = total B rs + total D rs ∧
    total A rs ≤ 1332*total heavy rs ∧
    90*total heavy rs ≤ total B rs ∧
    777888*total heavy rs ≤ 100*total B rs + 584*total A rs ∧
    185*total C rs ≤ 100*total D rs ∧
    (1880 ≤ total D rs ∨ 21*total C rs ≤ 10*total D rs) := by
  induction rs with
  | nil => simp [total]
  | cons r rs ih =>
    have h := r.budget (hr r (by simp))
    specialize ih (fun x hx => hr x (by simp [hx]))
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem finish (rs : List Radius) (S L E W H : Nat)
    (hr : ∀ r ∈ rs, Restricted r)
    (pairCount : total Q rs = 2*S)
    (cover : 435897 ≤ L+E) (shadow : 5*L ≤ 149*W+6*7770)
    (mono : W+H ≤ S)
    (links : 4*E+total G rs ≤ 34*(3*7770)+60*S+24*H) : 5114 ≤ S ∧ 511301 + 49*(S-W) ≤ 100*S := by
  have h := sumRadii rs hr
  by_cases k : 8 ≤ total heavy rs <;> by_cases j : 7 ≤ total heavy rs <;> omega

#print axioms baseline
#print axioms finish
end RadiusMoment

namespace RadiusMoment
open Radius Shadow37

/-- Only the compatibility of the two counts and the link estimate remain
as numerical premises, in addition to the data in Radius and Cube. -/
theorem fromFourSets (rs : List Radius) (x : Cube 37) (valid : x.layer 4 6)
    (pairCount : total Q rs = 2*x.mass.toNat)
    (links : 4*x.missed + total G rs ≤ 34*(3*7770) + 60*x.mass.toNat + 24*x.multi.toNat) :
    (5112 ≤ x.mass.toNat ∧ 10223 + (x.mass.toNat - x.present.mass.toNat) ≤ 2*x.mass.toNat) ∧
    ((∀ r ∈ rs, Restricted r) → 5114 ≤ x.mass.toNat ∧
      511301 + 49*(x.mass.toNat - x.present.mass.toNat) ≤ 100*x.mass.toNat) := by
  obtain ⟨cover, shadow, mono⟩ := Cube.count x valid
  constructor
  · exact (baseline rs _ _ _ _ _ pairCount (Nat.le_of_eq cover) shadow mono links)
  · intro hr
    exact (finish rs _ _ _ _ _ hr pairCount (Nat.le_of_eq cover) shadow mono links)

#print axioms fromFourSets
end RadiusMoment
namespace Collision37
open Shadow37 Graph37 RadiusMoment
inductive Ticket : Nat → Type where
  | done : Fin 6 → Ticket 0
  | bit {n : Nat} : Bool → Ticket n → Ticket (n+1)
namespace Ticket
variable {n : Nat}
def rank {n : Nat} : Ticket n → Int
  | done _ => 0
  | bit b t => if b then t.rank+1 else t.rank

def peel (b : Bool) : Ticket (n+1) → Option (Ticket n)
  | bit v t => if b = v then some t else none

def side (b : Bool) (xs : List (Ticket (n+1))) := xs.filterMap (peel b)

theorem memSide (b : Bool) (xs : List (Ticket (n+1))) (x : Ticket n) :
    x ∈ side b xs ↔ bit b x ∈ xs := by
  rw [side,List.mem_filterMap]
  constructor
  · rintro ⟨y,hy,h⟩
    cases y with
    | bit v t =>
      simp only [peel] at h
      split at h <;> simp_all
  · intro h
    exact ⟨bit b x, h, by simp [peel]⟩

theorem distinct (b : Bool) (xs : List (Ticket (n+1))) (h : xs.Nodup) :
    (side b xs).Nodup := by
  induction xs with
  | nil => simp [side]
  | cons y ys ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp h
    cases y with
    | bit v t =>
      by_cases e : b = v
      · subst v
        have hx : t ∉ side b ys := fun ht => hn ((memSide b ys t).mp ht)
        simpa [side,peel] using List.nodup_cons.mpr ⟨hx,ih ht⟩
      · simpa [side,peel,e] using ih ht

theorem partition (xs : List (Ticket (n+1))) :
    (side false xs).length + (side true xs).length = xs.length := by
  induction xs with
  | nil => simp [side]
  | cons y ys ih =>
    cases y with
    | bit v t =>
      cases v <;> simp [side,peel] at * <;> omega

def hist : (n : Nat) → List (Ticket n) → Cube n
  | 0, xs => .leaf xs.length
  | n+1, xs => .fork (hist n (side false xs)) (hist n (side true xs))

theorem mass (xs : List (Ticket n)) : (hist n xs).mass = xs.length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [hist,Cube.mass,ih]
    have := partition xs
    omega

theorem valid (xs : List (Ticket n)) (k : Int) (h : xs.Nodup)
    (r : ∀ t ∈ xs, rank t = k) : (hist n xs).layer k 6 := by
  induction n generalizing k with
  | zero =>
    have sub : xs ⊆ (List.finRange 6).map done := by
      intro x _
      cases x with
      | done v => exact List.mem_map.mpr ⟨v,List.mem_finRange v,rfl⟩
    have le := h.length_le_of_subset sub
    simp only [List.length_map,List.length_finRange] at le
    simp only [hist,Cube.layer]
    cases xs with
    | nil => exact Or.inl rfl
    | cons x l =>
      have hx := r x (by simp)
      cases x
      simp only [rank] at hx
      simp only [List.length_cons] at le ⊢
      omega
  | succ n ih =>
    simp only [hist,Cube.layer]
    constructor
    · apply ih _ k (distinct false xs h)
      intro t ht
      simpa [rank] using r _ ((memSide false xs t).mp ht)
    · apply ih _ (k-1) (distinct true xs h)
      intro t ht
      have hh := r _ ((memSide true xs t).mp ht)
      simp [rank] at hh
      omega
end Ticket

structure Marked where
  r : Radius
  label : V → V → Ticket 37
  four : ∀ i j, i < j → r.graph.edge i j = 1 → (label i j).rank = 4

def collect (f : V → List (Ticket 37)) := (List.finRange 37).flatMap f

theorem collectLen (f : V → List (Ticket 37)) :
    ((collect f).length : Int) = Graph37.sum (fun i => ((f i).length : Int)) := by
  unfold collect Graph37.sum
  rw [List.length_flatMap]
  induction List.finRange 37 with
  | nil => simp
  | cons i l ih => simp only [List.map_cons,List.sum_cons,Int.natCast_add,ih]

theorem copies (n : Nat) (v : Int) :
    (List.replicate n v).sum = (n : Int)*v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.sum_cons, ih]
    grind

theorem toIntSum (l : List Link) (f : Link → Nat) :
    (l.map (fun x => (f x : Int))).sum = (total f l : Int) := by
  induction l with
  | nil => simp [total]
  | cons x l ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Int.natCast_add]

namespace Marked
def one (a : Marked) (i j : V) : List (Ticket 37) :=
  if i < j ∧ a.r.graph.edge i j = 1 then [a.label i j] else []
def entries (a : Marked) := collect (fun i => collect (a.one i))
def num (a : Marked) (i j : V) : Int := (a.one i j).length

theorem oriented (a : Marked) (i j : V) :
    a.r.graph.edge i j = a.num i j + a.num j i := by
  have he := a.r.graph.symm i j
  have hb := a.r.graph.binary i j
  have hz : i = j → a.r.graph.edge i j = 0 := by
    rintro rfl
    exact a.r.graph.loopless i
  unfold num one
  split <;> split <;> simp <;> grind

theorem edgeCount (a : Marked) : a.r.Q = 2*a.entries.length := by
  have h : a.r.graph.Q = (a.r.Q : Int) := by
    unfold Graph.Q Graph37.sum Radius.Q
    rw [a.r.degrees, List.sum_append, copies, toIntSum a.r.links Link.q]
    grind
  have e : (a.entries.length : Int) =
      Graph37.sum (fun i => Graph37.sum (a.num i)) := by
    unfold entries
    rw [collectLen]
    exact congrArg Graph37.sum (funext fun i => collectLen (a.one i))
  have p : a.r.graph.Q = 2*(a.entries.length : Int) := by
    unfold Graph.Q Graph.d
    have hg : a.r.graph.edge = fun i j => a.num i j + a.num j i :=
      funext fun i => funext fun j => a.oriented i j
    rw [hg]
    simp only [Graph37.plus]
    rw [← Graph37.swap a.num,e]
    omega
  omega

theorem rankFour (a : Marked) (t : Ticket 37) (ht : t ∈ a.entries) : t.rank = 4 := by
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ht
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hi
  unfold one at hj
  split at hj
  · rename_i h
    obtain rfl := List.mem_singleton.mp hj
    exact a.four _ _ h.1 h.2
  · simp at hj
end Marked

def radii (xs : List Marked) := xs.map Marked.r
def records (xs : List Marked) := xs.flatMap Marked.entries
def weights (xs : List Marked) := Ticket.hist 37 (records xs)

theorem handshake (xs : List Marked) :
    total Radius.Q (radii xs) = 2*(records xs).length := by
  induction xs with
  | nil => simp [total,radii,records]
  | cons a xs ih =>
    have h := a.edgeCount
    simp only [total,radii,records,List.map_cons,List.sum_cons,List.flatMap_cons,
      List.length_append] at ih ⊢
    omega

theorem pairCount (xs : List Marked) :
    total Radius.Q (radii xs) = 2*(weights xs).mass.toNat := by
  rw [handshake, weights, Ticket.mass, Int.toNat_natCast]

theorem valid (xs : List Marked) (unique : (records xs).Nodup) :
    (weights xs).layer 4 6 := by
  apply Ticket.valid _ _ unique
  intro t ht
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp ht
  exact a.rankFour t ha

theorem fromEdges (xs : List Marked) (unique : (records xs).Nodup)
    (links : 4*(weights xs).missed + total Radius.G (radii xs) ≤
      34*(3*7770) + 60*(records xs).length + 24*(weights xs).multi.toNat) :
    (5112 ≤ (records xs).length ∧ 10223 + ((records xs).length -
      (weights xs).present.mass.toNat) ≤ 2*(records xs).length) ∧
    ((∀ r ∈ radii xs, Radius.Restricted r) → 5114 ≤ (records xs).length ∧
      511301 + 49*((records xs).length - (weights xs).present.mass.toNat)
        ≤ 100*(records xs).length) := by
  have eq : (weights xs).mass.toNat = (records xs).length := by
    rw [weights, Ticket.mass, Int.toNat_natCast]
  rw [← eq] at links ⊢
  exact fromFourSets _ _ (valid xs unique) (pairCount xs) links

#print axioms pairCount
#print axioms valid
#print axioms fromEdges
end Collision37
namespace LinkBound
set_option maxHeartbeats 1500000
variable {n : Nat}
def s (f : Fin n → Int) := ((List.finRange n).map f).sum

theorem plus (f g : Fin n → Int) : s (fun i => f i + g i) = s f + s g := by
  unfold s
  induction List.finRange n with
  | nil => simp
  | cons i l ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem scale (a : Int) (f : Fin n → Int) : s (fun i => a*f i) = a*s f := by
  unfold s
  induction List.finRange n with
  | nil => simp
  | cons i l ih => simp only [List.map_cons,List.sum_cons,ih,Int.mul_add]

theorem constant (a : Int) : s (fun _ : Fin n => a) = n*a := by
  have aux (l : List (Fin n)) : (l.map (fun _ => a)).sum = (l.length : Int)*a := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons,List.sum_cons,ih,List.length_cons]
      grind
  simpa [s] using aux (List.finRange n)

theorem mono (f g : Fin n → Int) (h : ∀ i, f i ≤ g i) : s f ≤ s g := by
  unfold s
  induction List.finRange n with
  | nil => simp
  | cons i l ih => simp only [List.map_cons,List.sum_cons]; have := h i; omega

theorem swap (F : Fin n → Fin n → Int) :
    s (fun i => s (F i)) = s (fun j => s (fun i => F i j)) := by
  have aux (l : List (Fin n)) :
      (l.map (fun i => s (F i))).sum = s (fun j => (l.map (fun i => F i j)).sum) := by
    induction l with
    | nil => simp only [List.map_nil,List.sum_nil,constant,Int.mul_zero]
    | cons i l ih => simp only [List.map_cons,List.sum_cons,plus,ih]
  exact aux (List.finRange n)

theorem delta (i : Fin n) (v : Int) : s (fun j => if i = j then v else 0) = v := by
  have aux (l : List (Fin n)) (h : l.Nodup) :
      (l.map (fun j => if i = j then v else (0 : Int))).sum = if i ∈ l then v else 0 := by
    induction l with
    | nil => simp
    | cons j l ih =>
      obtain ⟨hj,hl⟩ := List.nodup_cons.mp h
      simp only [List.map_cons,List.sum_cons,ih hl,List.mem_cons]
      by_cases e : i = j
      · subst j; simp [hj]
      · simp [e]
  simpa [s] using aux (List.finRange n) (List.nodup_finRange n)

structure Line (n : Nat) where
  a : Fin n → Fin n → Int
  binary : ∀ i j, a i j = 0 ∨ a i j = 1
  symm : ∀ i j, a i j = a j i
  loopless : ∀ i, a i i = 0
  cap : ∀ i, s (a i) ≤ 2

namespace Line
def d (g : Line n) (i : Fin n) := s (g.a i)
def common (g : Line n) (i j : Fin n) := s (fun k => g.a i k * g.a j k)
def free (g : Line n) (i j : Fin n) : Int :=
  if i ≠ j ∧ g.a i j = 0 ∧ g.common i j = 0 then 1 else 0
def U (g : Line n) := s (fun i => s (g.free i))
def T (g : Line n) := s (fun i => s (fun j => g.a i j * g.common i j))
def leaves (g : Line n) := s (fun i => if g.d i = 1 then 1 else 0)

theorem diag (g : Line n) (i : Fin n) : g.common i i = g.d i := by
  unfold common d
  apply congrArg s
  funext k
  rcases g.binary i k with h | h <;> simp [h]

theorem two (g : Line n) (i j : Fin n) : g.common i j ≤ 2 := by
  apply Int.le_trans _ (g.cap i)
  apply mono
  intro k
  rcases g.binary i k with h | h <;> rcases g.binary j k with t | t <;> simp [h,t]

theorem point (g : Line n) (i j : Fin n) :
    2*g.free i j + 2*g.a i j + (if i = j then 2 else 0) + g.common i j ≤
    2 + (if i = j then g.d i else 0) + g.a i j*g.common i j := by
  by_cases e : i = j
  · subst j; simp [free,g.loopless,diag]
  · have := g.two i j
    rcases g.binary i j with h | h <;> simp [free,e,h] <;> split <;> omega

theorem squares (g : Line n) :
    s (fun i => s (g.common i)) = s (fun i => g.d i * g.d i) := by
  have row (i : Fin n) : s (g.common i) = s (fun k => g.a i k * g.d k) := by
    unfold common
    rw [swap (fun j k => g.a i k * g.a j k)]
    apply congrArg s
    funext k
    rw [scale]
    have eq : (fun j => g.a j k) = g.a k := funext (fun j => g.symm j k)
    rw [eq]; rfl
  simp only [row]
  rw [swap (fun i k => g.a i k * g.d k)]
  apply congrArg s
  funext k
  have eq : (fun i => g.a i k * g.d k) = (fun i => g.d k * g.a k i) := by
    funext i; rw [g.symm i k, Int.mul_comm]
  rw [eq,scale]; rfl

theorem degree (g : Line n) :
    s (fun i => g.d i * g.d i) + g.leaves = 2*s g.d := by
  unfold leaves
  rw [← plus, ← scale]
  apply congrArg s
  funext i
  have low : 0 ≤ g.d i := by
    have h := mono (fun _ => 0) (g.a i) (fun j => by have := g.binary i j; omega)
    rw [constant,Int.mul_zero] at h
    exact h
  have hi : g.d i ≤ 2 := g.cap i
  have v : g.d i = 0 ∨ g.d i = 1 ∨ g.d i = 2 := by omega
  rcases v with h | h | h <;> simp [h]

theorem localBound (g : Line n) (q e loss : Nat)
    (hand : s g.d = 2*(q : Int)) (mixed : g.leaves = (e : Int))
    (eq : loss + 2*n*n + e = 36*n + 36*q) :
    2*g.U + (loss : Int) ≤ 34*n + 30*q + g.T := by
  have h := mono _ _ (fun i => mono _ _ (g.point i))
  simp only [plus,scale,delta,constant] at h
  have z := g.squares
  have v := g.degree
  unfold U T
  unfold d at hand v z h
  have eq' := congrArg (fun x : Nat => (x : Int)) eq
  simp only [Int.natCast_add,Int.natCast_mul] at eq'
  grind
end Line

open RadiusMoment Collision37
structure Profile where
  m : Nat
  q : Nat
  e : Nat
  g : Nat
  loss : g + 2*m*m + e = 36*m+36*q

def full : Profile := ⟨36,36,0,0,by decide⟩
def profile (x : Link) : Profile := ⟨x.m,x.q,x.e,x.g,x.defg⟩
def block (r : Radius) := List.replicate r.t full ++ r.links.map profile
def layout (rs : List Radius) := rs.flatMap block

theorem blockTotals (r : Radius) : total Profile.q (block r) = r.Q ∧
    total Profile.g (block r) = r.G := by
  have rep (n v : Nat) : (List.replicate n v).sum = n*v := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.replicate_succ,List.sum_cons,ih,Nat.succ_mul,Nat.add_comm]
  simp [total,block,List.sum_append,rep,full,profile,Radius.Q,Radius.G,Nat.mul_comm,
    Function.comp_def]

theorem layoutTotals (rs : List Radius) : total Profile.q (layout rs) = total Radius.Q rs ∧
    total Profile.g (layout rs) = total Radius.G rs := by
  induction rs with
  | nil => simp [total,layout]
  | cons r rs ih =>
    have h := blockTotals r
    simp only [total, layout, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons,List.sum_cons] at h ih ⊢
    omega

structure Model where
  p : Profile
  graph : Line p.m
  hand : s graph.d = 2*(p.q : Int)
  mixed : graph.leaves = (p.e : Int)

def ordered (ys : List Model) := (ys.map fun y => y.graph.U).sum
def triples (ys : List Model) := (ys.map fun y => y.graph.T).sum

theorem aggregate (ys : List Model) :
    2*ordered ys + (total Profile.g (ys.map Model.p) : Int) ≤
    34*(total Profile.m (ys.map Model.p) : Int) +
    30*(total Profile.q (ys.map Model.p) : Int) + triples ys := by
  induction ys with
  | nil => simp [ordered,triples,total]
  | cons y ys ih =>
    have h := y.graph.localBound y.p.q y.p.e y.p.g y.hand y.mixed y.p.loss
    simp only [ordered,triples,total,List.map_cons,List.sum_cons,Int.natCast_add] at ih ⊢
    omega

theorem fromLines (xs : List Marked) (unique : (records xs).Nodup)
    (ys : List Model) (fits : ys.map Model.p = layout (radii xs))
    (size : total Profile.m (layout (radii xs)) ≤ 3*7770)
    (cover : 2*((weights xs).missed : Int) ≤ ordered ys)
    (triangles : triples ys ≤ 24*((weights xs).multi.toNat : Int)) :
    (5112 ≤ (records xs).length ∧ 10223 + ((records xs).length -
      (weights xs).present.mass.toNat) ≤ 2*(records xs).length) ∧
    ((∀ r ∈ radii xs, Radius.Restricted r) → 5114 ≤ (records xs).length ∧
      511301 + 49*((records xs).length - (weights xs).present.mass.toNat)
        ≤ 100*(records xs).length) := by
  apply fromEdges xs unique
  obtain ⟨hq,hg⟩ := layoutTotals (radii xs)
  have hc := handshake xs
  have h := aggregate ys
  rw [fits,hg,hq,hc] at h
  omega

#print axioms Line.localBound
#print axioms fromLines
end LinkBound
namespace LinkSlots
open LinkBound RadiusMoment Collision37 Shadow37
variable {n : Nat}
abbrev Path := List Bool

def paths {n : Nat} (test : Int → Int → Bool) : Cube n → Int → List Path
  | .leaf a, k => if test a k then [[]] else []
  | .fork a b, k => (paths test a k).map (false :: ·) ++
                      (paths test b (k-1)).map (true :: ·)

theorem distinct (test : Int → Int → Bool) (x : Cube n) (k : Int) :
    (paths test x k).Nodup := by
  induction x generalizing k with
  | leaf => simp only [paths]; split <;> simp
  | fork a b ia ib =>
    rw [paths,List.nodup_append]
    refine ⟨?_,?_,?_⟩
    · unfold List.Nodup; rw [List.pairwise_map]
      exact List.Pairwise.imp (by intro u v h e; exact h (List.cons.inj e).2) (ia k)
    · unfold List.Nodup; rw [List.pairwise_map]
      exact List.Pairwise.imp (by intro u v h e; exact h (List.cons.inj e).2) (ib (k-1))
    · intro u hu v hv
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
      simp

def blank (v k : Int) := decide (k = 0 ∧ v = 0)
def multiTest (v _k : Int) := decide (2 ≤ v)
def rankOnly (_v k : Int) := decide (k = 0)

theorem pathSizes (x : Cube n) (k : Int) :
    ((paths blank x k).length : Int) = x.empty k ∧
    ((paths multiTest x k).length : Int) = x.multi ∧
    ((paths rankOnly x k).length : Int) = Cube.slots n k := by
  induction x generalizing k with
  | leaf a =>
    simp [paths,blank,multiTest,rankOnly,Cube.empty,Cube.multi,Cube.slots]
    split <;> split <;> simp_all <;> split <;> simp_all
  | fork a b ia ib =>
    have := ia k
    have := ib (k-1)
    rw [Cube.pascal]
    simp only [paths,List.length_append,List.length_map,Cube.empty,Cube.multi]
    omega

def slots (l : List Path) (p : Nat) :=
  l.flatMap (fun x => (List.finRange p).map (fun i => (x,i)))

theorem slotSize (l : List Path) (p : Nat) : (slots l p).length = p*l.length := by
  induction l with
  | nil => simp [slots]
  | cons a l ih =>
    simp only [slots,List.flatMap_cons,List.length_append,List.length_map,List.length_finRange,
      List.length_cons,Nat.mul_succ] at *
    omega

theorem noDup (l : List Path) (h : l.Nodup) (p : Nat) : (slots l p).Nodup := by
  induction l with
  | nil => simp [slots]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    rw [slots,List.flatMap_cons,List.nodup_append]
    refine ⟨?_,ih hl,?_⟩
    · unfold List.Nodup; rw [List.pairwise_map]
      exact List.Pairwise.imp (by intro u v h e; exact h (Prod.mk.inj e).2) (List.nodup_finRange p)
    · intro u hu v hv
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨x,hx,hv⟩ := List.mem_flatMap.mp hv
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
      intro e
      exact ha ((Prod.mk.inj e).1.symm ▸ hx)

def gather {α : Type} (f : Fin n → List α) := (List.finRange n).flatMap f
theorem gatherSize {α : Type} (f : Fin n → List α) :
    ((gather f).length : Int) = s (fun i => ((f i).length : Int)) := by
  unfold gather s
  rw [List.length_flatMap]
  induction List.finRange n with
  | nil => simp
  | cons i l ih => simp only [List.map_cons,List.sum_cons,Int.natCast_add,ih]

structure Tags (y : Model) where
  vertex : Fin y.p.m → Path × Fin 3
  pair : Fin y.p.m → Fin y.p.m → Path × Fin 2
  triangle : Fin y.p.m → Fin y.p.m → Fin y.p.m → Path × Fin 24

variable {y : Model}
def vertices (t : Tags y) := (List.finRange y.p.m).map t.vertex
def pairs (t : Tags y) := gather (fun i => gather (fun j =>
  if y.graph.free i j = 1 then [t.pair i j] else []))
def cycles (t : Tags y) := gather (fun i => gather (fun j => gather (fun k =>
  if y.graph.a i j * (y.graph.a i k * y.graph.a j k) = 1 then [t.triangle i j k] else [])))

theorem pairSize (t : Tags y) : ((pairs t).length : Int) = y.graph.U := by
  simp only [pairs,gatherSize,Line.U]
  apply congrArg s; funext i; apply congrArg s; funext j
  unfold Line.free
  split <;> simp

theorem cycleSize (t : Tags y) : ((cycles t).length : Int) = y.graph.T := by
  simp only [cycles,gatherSize,Line.T,Line.common]
  apply congrArg s; funext i; apply congrArg s; funext j
  rw [← scale]
  apply congrArg s; funext k
  rcases y.graph.binary i j with a | a <;> rcases y.graph.binary i k with b | b <;>
    rcases y.graph.binary j k with c | c <;> simp [a,b,c]

abbrev Tagged := (y : Model) × Tags y
def models (ts : List Tagged) := ts.map Sigma.fst
def allV (ts : List Tagged) := ts.flatMap fun t => vertices t.2
def allP (ts : List Tagged) := ts.flatMap fun t => pairs t.2
def allT (ts : List Tagged) := ts.flatMap fun t => cycles t.2

theorem sizes (ts : List Tagged) :
    (allV ts).length = total Profile.m ((models ts).map Model.p) ∧
    ((allP ts).length : Int) = ordered (models ts) ∧
    ((allT ts).length : Int) = triples (models ts) := by
  induction ts with
  | nil => simp [allV,allP,allT,total,models,ordered,triples]
  | cons t ts ih =>
    simp only [allV,allP,allT,models,ordered,triples,total,List.flatMap_cons,
      List.map_cons,List.sum_cons,List.length_append,Int.natCast_add,pairSize,cycleSize,
      vertices,List.length_map,List.length_finRange] at ih ⊢
    omega

theorem fromTags (xs : List Marked) (unique : (records xs).Nodup)
    (ts : List Tagged) (fits : (models ts).map Model.p = layout (radii xs))
    (vUnique : (allV ts).Nodup)
    (vRange : allV ts ⊆ slots (paths rankOnly (weights xs) 3) 3)
    (cover : slots (paths blank (weights xs).present.up 5) 2 ⊆ allP ts)
    (tUnique : (allT ts).Nodup)
    (tRange : allT ts ⊆ slots (paths multiTest (weights xs) 4) 24) :
    (5112 ≤ (records xs).length ∧ 10223 + ((records xs).length -
      (weights xs).present.mass.toNat) ≤ 2*(records xs).length) ∧
    ((∀ r ∈ radii xs, Radius.Restricted r) → 5114 ≤ (records xs).length ∧
      511301 + 49*((records xs).length - (weights xs).present.mass.toNat)
        ≤ 100*(records xs).length) := by
  obtain ⟨hv,hp,ht⟩ := sizes ts
  rw [fits] at hv
  apply fromLines xs unique (models ts) fits
  · have h := vUnique.length_le_of_subset vRange
    rw [slotSize] at h
    have h3 := (pathSizes (weights xs) 3).2.2
    rw [Cube.triples] at h3
    omega
  · have h := (noDup _ (distinct blank (weights xs).present.up 5) 2).length_le_of_subset cover
    rw [slotSize] at h
    have h5 := (pathSizes (weights xs).present.up 5).1
    unfold Cube.missed
    omega
  · have h := tUnique.length_le_of_subset tRange
    rw [slotSize] at h
    have h4 := (pathSizes (weights xs) 4).2.1
    omega

#print axioms fromTags
end LinkSlots

namespace LinkSlots
open Collision37 RadiusMoment Shadow37 LinkBound

def trace {n : Nat} : Ticket n → Path
  | .done _ => []
  | .bit b t => b :: trace t

theorem twoRecords {n : Nat} (xs : List (Ticket n)) (a b : Ticket n)
    (ha : a ∈ xs) (hb : b ∈ xs) (ne : a ≠ b) (same : trace a = trace b)
    (k : Int) : trace a ∈ paths multiTest (Ticket.hist n xs) k := by
  induction n generalizing k with
  | zero =>
    have h : [a,b].Nodup := by simp [ne]
    have sub : [a,b] ⊆ xs := by
      intro c hc
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl | rfl <;> assumption
    have le := h.length_le_of_subset sub
    have hh : (2 : Int) ≤ xs.length := by simp at le; omega
    cases a
    simp [trace,paths,Ticket.hist,multiTest,hh]
  | succ n ih =>
    cases a with
    | bit u a =>
      cases b with
      | bit v b =>
        obtain ⟨rfl,he⟩ := List.cons.inj same
        have hne : a ≠ b := fun h => ne (by rw [h])
        have aa := (Ticket.memSide u xs a).mpr ha
        have bb := (Ticket.memSide u xs b).mpr hb
        cases u
        · rw [Ticket.hist, paths]
          exact List.mem_append_left _ (List.mem_map.mpr ⟨_,ih _ a b aa bb hne he k,rfl⟩)
        · rw [Ticket.hist, paths]
          exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih _ a b aa bb hne he (k-1),rfl⟩)

def TwoOn (xs : List Marked) (p : Path) : Prop :=
  ∃ a ∈ records xs, ∃ b ∈ records xs, a ≠ b ∧ trace a = p ∧ trace b = p

theorem rangeOfTwo (xs : List Marked) (ts : List Tagged)
    (hw : ∀ t ∈ allT ts, TwoOn xs t.1) :
    allT ts ⊆ slots (paths multiTest (weights xs) 4) 24 := by
  intro t ht
  obtain ⟨a,ha,b,hb,ne,ea,eb⟩ := hw t ht
  have hh := twoRecords _ a b ha hb ne (ea.trans eb.symm) 4
  rw [ea] at hh
  exact List.mem_flatMap.mpr ⟨t.1,hh,List.mem_map.mpr ⟨t.2,List.mem_finRange _,rfl⟩⟩

theorem fromTwo (xs : List Marked) (unique : (records xs).Nodup)
    (ts : List Tagged) (fits : (models ts).map Model.p = layout (radii xs))
    (vUnique : (allV ts).Nodup)
    (vRange : allV ts ⊆ slots (paths rankOnly (weights xs) 3) 3)
    (cover : slots (paths blank (weights xs).present.up 5) 2 ⊆ allP ts)
    (tUnique : (allT ts).Nodup)
    (hw : ∀ t ∈ allT ts, TwoOn xs t.1) :
    (5112 ≤ (records xs).length ∧ 10223 + ((records xs).length -
      (weights xs).present.mass.toNat) ≤ 2*(records xs).length) ∧
    ((∀ r ∈ radii xs, Radius.Restricted r) → 5114 ≤ (records xs).length ∧
      511301 + 49*((records xs).length - (weights xs).present.mass.toNat)
        ≤ 100*(records xs).length) := by
  exact fromTags xs unique ts fits vUnique vRange cover tUnique (rangeOfTwo xs ts hw)

#print axioms fromTwo
end LinkSlots

namespace LinkSlots
open Collision37 RadiusMoment Shadow37 LinkBound Graph37

/-- At one apex, encode the union of two incident link edges and the apex. -/
noncomputable def fourPath (a : V) (E F : V → Prop) : Path := by
  classical
  exact (List.finRange 37).map (fun v => decide (v = a ∨ E v ∨ F v))

/-- The local incidence data needed for an ordered triangle.
The decoder uses the fixed apex to recover the other end of the repeated chord. -/
structure Incidence (xs : List Marked) (t : Tagged) where
  apex : V
  ends : Fin t.1.p.m → V → Prop
  two : ∀ i u v w, ends i u → ends i v → ends i w → u ≠ v → w = u ∨ w = v
  noStar : ∀ i j k v, i ≠ j → i ≠ k → j ≠ k →
    ends i v → ends j v → ends k v → False
  decode : Ticket 37 → V
  meet : ∀ i j, t.1.graph.a i j = 1 →
    ∃ b ∈ records xs, ends i (decode b) ∧ ends j (decode b) ∧
      trace b = fourPath apex (ends i) (ends j)
  label : ∀ i j k, t.1.graph.a i j = 1 → t.1.graph.a i k = 1 →
    t.1.graph.a j k = 1 → (t.2.triangle i j k).1 = fourPath apex (ends i) (ends j)

theorem triangleWitness {xs : List Marked} {t : Tagged} (h : Incidence xs t)
    (i j k : Fin t.1.p.m) (ij : t.1.graph.a i j = 1)
    (ik : t.1.graph.a i k = 1) (jk : t.1.graph.a j k = 1) :
    TwoOn xs (t.2.triangle i j k).1 := by
  have neq (u v : Fin t.1.p.m) (e : t.1.graph.a u v = 1) : u ≠ v := by
    rintro rfl
    rw [t.1.graph.loopless] at e
    contradiction
  have ns := h.noStar i j k
  have no := fun v => ns v (neq _ _ ij) (neq _ _ ik) (neq _ _ jk)
  obtain ⟨b,hb,bi,bj,eb⟩ := h.meet i j ij
  obtain ⟨c,hc,ci,ck,ec⟩ := h.meet i k ik
  obtain ⟨d,_,dj,dk,_⟩ := h.meet j k jk
  have bc : b ≠ c := by rintro rfl; exact no _ bi bj ck
  have bd : h.decode b ≠ h.decode d := fun e => no _ bi bj (e.symm ▸ dk)
  have cd : h.decode c ≠ h.decode d := fun e => no _ ci (e.symm ▸ dj) ck
  rw [h.label i j k ij ik jk]
  refine ⟨b,hb,c,hc,bc,eb,ec.trans ?_⟩
  unfold fourPath
  apply congrArg (fun f : V → Bool => (List.finRange 37).map f)
  funext v
  have left : h.ends k v → h.ends i v ∨ h.ends j v := by
    intro hv
    rcases h.two k _ _ v ck dk hv cd with rfl | rfl
    · exact Or.inl ci
    · exact Or.inr dj
  have right : h.ends j v → h.ends i v ∨ h.ends k v := by
    intro hv
    rcases h.two j _ _ v bj dj hv bd with rfl | rfl
    · exact Or.inl bi
    · exact Or.inr dk
  grind

theorem allWitnesses (xs : List Marked) (ts : List Tagged)
    (h : ∀ t ∈ ts, Nonempty (Incidence xs t)) :
    ∀ z ∈ allT ts, TwoOn xs z.1 := by
  intro z hz
  obtain ⟨t,ht,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hz
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hi
  obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp hj
  split at hk
  · rename_i e
    obtain rfl := List.mem_singleton.mp hk
    obtain ⟨hts⟩ := h t ht
    apply triangleWitness hts i j k
    all_goals
      have a := t.1.graph.binary i j
      have b := t.1.graph.binary i k
      have c := t.1.graph.binary j k
      grind
  · simp at hk

theorem fromIncidences (xs : List Marked) (unique : (records xs).Nodup)
    (ts : List Tagged) (fits : (models ts).map Model.p = layout (radii xs))
    (vUnique : (allV ts).Nodup)
    (vRange : allV ts ⊆ slots (paths rankOnly (weights xs) 3) 3)
    (cover : slots (paths blank (weights xs).present.up 5) 2 ⊆ allP ts)
    (tUnique : (allT ts).Nodup)
    (localData : ∀ t ∈ ts, Nonempty (Incidence xs t)) :
    (5112 ≤ (records xs).length ∧ 10223 + ((records xs).length -
      (weights xs).present.mass.toNat) ≤ 2*(records xs).length) ∧
    ((∀ r ∈ radii xs, Radius.Restricted r) → 5114 ≤ (records xs).length ∧
      511301 + 49*((records xs).length - (weights xs).present.mass.toNat)
        ≤ 100*(records xs).length) := by
  exact fromTwo xs unique ts fits vUnique vRange cover tUnique (allWitnesses xs ts localData)

#print axioms fromIncidences
end LinkSlots
namespace LinkBound
open RadiusMoment Collision37
set_option maxHeartbeats 300000
namespace Line
variable {n : Nat}
def opposite (g : Line n) (i j : Fin n) : Int :=
  if i ≠ j ∧ g.a i j = 0 ∧ g.common i j = 2 then 1 else 0
def D (g : Line n) := s (fun i => s (g.opposite i))

theorem sharpPoint (g : Line n) (i j : Fin n) :
    2*g.free i j + 2*g.a i j + (if i = j then 2 else 0) + 2*g.common i j ≤
    2 + (if i = j then 2*g.d i else 0) + 2*(g.a i j*g.common i j) + 2*g.opposite i j := by
  by_cases e : i = j
  · subst j; simp [free,opposite,g.loopless,diag]
  · have := g.two i j
    rcases g.binary i j with h | h
    · simp [free,opposite,e,h]; split <;> split <;> omega
    · simp [free,opposite,e,h]

theorem sharpLocal (g : Line n) (q e loss : Nat)
    (hand : s g.d = 2*(q : Int)) (mixed : g.leaves = (e : Int))
    (eq : loss + 2*n*n + e = 36*n + 36*q) :
    2*g.U + (loss : Int) ≤ 34*n + 28*q + e + 2*g.T + 2*g.D := by
  have h := mono _ _ (fun i => mono _ _ (g.sharpPoint i))
  simp only [plus,scale,delta,constant] at h
  have z := g.squares
  have v := g.degree
  unfold U T D
  unfold d at hand v z h
  have eq' := congrArg (fun x : Nat => (x : Int)) eq
  simp only [Int.natCast_add,Int.natCast_mul] at eq'
  rw [show ((2 : Nat) : Int) = 2 by rfl] at eq'
  rw [Int.mul_comm (n : Int) 2, ← Int.mul_assoc, Int.mul_comm (n : Int) 2] at h
  omega
end Line

def opposites (ys : List Model) := (ys.map fun y => y.graph.D).sum

theorem sharpSum (ys : List Model) :
    2*ordered ys + (total Profile.g (ys.map Model.p) : Int) ≤
    34*(total Profile.m (ys.map Model.p) : Int) +
    28*(total Profile.q (ys.map Model.p) : Int) +
    (total Profile.e (ys.map Model.p) : Int) + 2*triples ys + 2*opposites ys := by
  induction ys with
  | nil => simp [ordered,triples,opposites,total]
  | cons y ys ih =>
    have h := y.graph.sharpLocal y.p.q y.p.e y.p.g y.hand y.mixed y.p.loss
    simp only [ordered,triples,opposites,total,List.map_cons,List.sum_cons,Int.natCast_add] at ih ⊢
    omega

theorem mixedLoss (m q e g : Nat) (small : m ≤ 35)
    (cap : 2*m ≤ 36+q) (deg : q ≤ m) (left : e ≤ 2*q)
    (right : e + 2*q ≤ 2*m) (defg : g + 2*m*m + e = 36*m+36*q) :
    5*e ≤ g := by
  have values : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨
      m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 ∨ m = 17 ∨ m = 18 ∨ m = 19 ∨
      m = 20 ∨ m = 21 ∨ m = 22 ∨ m = 23 ∨ m = 24 ∨ m = 25 ∨ m = 26 ∨ m = 27 ∨ m = 28 ∨ m = 29 ∨
      m = 30 ∨ m = 31 ∨ m = 32 ∨ m = 33 ∨ m = 34 ∨ m = 35 := by omega
  rcases values with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem layoutLoss (rs : List Radius) : 5*total Profile.e (layout rs) ≤ total Profile.g (layout rs) := by
  have aux (l : List Profile) (h : ∀ p ∈ l, 5*p.e ≤ p.g) :
      5*total Profile.e l ≤ total Profile.g l := by
    induction l with
    | nil => simp [total]
    | cons a l ih =>
      have h1 := h a (by simp)
      specialize ih (fun p hp => h p (by simp [hp]))
      simp only [total,List.map_cons,List.sum_cons] at ih ⊢
      omega
  apply aux
  intro p hp
  obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp hp
  rcases List.mem_append.mp hr with hf | hl
  · have e := (List.mem_replicate.mp hf).2
    subst p; decide
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp hl
    exact mixedLoss _ _ _ _ x.small x.cap x.deg x.left x.right x.defg

open Radius
theorem arithmetic (S W H G E L : Nat)
    (cv : 435897 = L + E) (sh : 5*L ≤ 149*W + 6*7770)
    (mo : W + H ≤ S)
    (b : 4*E + G ≤ 34*23310 + 60*S + 24*H)
    (z : 20*E + 4*G ≤ 170*23310 + 280*S + 1560*H) :
    4568760 + 5*G + 476*H ≤ 896*S ∧
    4568760 + 4*G ≤ 876*S + 964*H := by
  constructor
  · clear z; omega
  · clear b; omega

theorem totals (S H G E M F : Nat) (U T D : Int)
    (size : M ≤ 3*7770) (cover : 2*(E : Int) ≤ U)
    (triangles : T ≤ 24*(H : Int)) (sq : D ≤ 132*(H : Int))
    (w : 5*F ≤ G)
    (h : 2*U + (G : Int) ≤ 34*M + 30*((2*S : Nat) : Int) + T)
    (z : 2*U + (G : Int) ≤ 34*M + 28*((2*S : Nat) : Int) + F + 2*T + 2*D) :
    4*E + G ≤ 34*23310 + 60*S + 24*H ∧
    20*E + 4*G ≤ 170*23310 + 280*S + 1560*H := by
  constructor
  · clear z sq w; omega
  · clear h; omega

theorem trade (xs : List Marked) (unique : (records xs).Nodup)
    (ys : List Model) (fits : ys.map Model.p = layout (radii xs))
    (size : total Profile.m (layout (radii xs)) ≤ 3*7770)
    (cover : 2*((weights xs).missed : Int) ≤ ordered ys)
    (triangles : triples ys ≤ 24*((weights xs).multi.toNat : Int))
    (sq : opposites ys ≤ 132*((weights xs).multi.toNat : Int)) :
    4568760 + 5*total G (radii xs) + 476*(weights xs).multi.toNat ≤ 896*(records xs).length ∧
    4568760 + 4*total G (radii xs) ≤ 876*(records xs).length + 964*(weights xs).multi.toNat := by
  obtain ⟨hq,hg⟩ := layoutTotals (radii xs)
  have hc := handshake xs
  have h := aggregate ys
  have z := sharpSum ys
  have w := layoutLoss (radii xs)
  rw [hg] at w
  rw [fits,hg,hq,hc] at h z
  obtain ⟨cv,sh,mo⟩ := Shadow37.Cube.count (weights xs) (valid xs unique)
  have mx : (weights xs).mass.toNat = (records xs).length := by
    rw [weights, Ticket.mass, Int.toNat_natCast]
  rw [mx] at mo
  obtain ⟨hb,hz⟩ := totals (records xs).length (weights xs).multi.toNat
    (total G (radii xs)) (weights xs).missed _ _ _ _ _ size cover triangles sq w h z
  exact arithmetic _ _ _ _ _ _ cv sh mo hb hz

theorem cutoff (rs : List Radius) (S H : Nat) (pq : total Q rs = 2*S)
    (low : 4568760 + 5*total G rs + 476*H ≤ 896*S)
    (high : 4568760 + 4*total G rs ≤ 876*S + 964*H) :
    5147 ≤ S ∧ (S ≤ 5150 → 67 ≤ H ∧ H ≤ 77) ∧
    ((∀ r ∈ rs, Restricted r) → 5149 ≤ S) := by
  constructor
  · have h := sumRounded rs
    by_cases k : 8 ≤ total flag rs <;> omega
  constructor
  · have h := sumRounded rs
    by_cases k : 8 ≤ total flag rs <;> omega
  · intro hr
    have h := sumRadii rs hr
    by_cases k : 8 ≤ total heavy rs <;> by_cases j : 7 ≤ total heavy rs <;> omega

theorem squareBound (xs : List Marked) (unique : (records xs).Nodup)
    (ys : List Model) (fits : ys.map Model.p = layout (radii xs))
    (size : total Profile.m (layout (radii xs)) ≤ 3*7770)
    (cover : 2*((weights xs).missed : Int) ≤ ordered ys)
    (triangles : triples ys ≤ 24*((weights xs).multi.toNat : Int))
    (sq : opposites ys ≤ 132*((weights xs).multi.toNat : Int)) :
    5147 ≤ (records xs).length ∧
    ((records xs).length ≤ 5150 → 67 ≤ (weights xs).multi.toNat ∧ (weights xs).multi.toNat ≤ 77) ∧
    ((∀ r ∈ radii xs, Restricted r) → 5149 ≤ (records xs).length) := by
  obtain ⟨hl,hh⟩ := trade xs unique ys fits size cover triangles sq
  exact cutoff _ _ _ (handshake xs) hl hh
#print axioms squareBound
end LinkBound

namespace LinkSlots
open LinkBound RadiusMoment Collision37 Shadow37
abbrev SquareTag (t : Tagged) := Fin t.1.p.m → Fin t.1.p.m → Path × Fin 132

def squareList (t : Tagged) (f : SquareTag t) := gather (fun i => gather (fun j =>
  if t.1.graph.opposite i j = 1 then [f i j] else []))
def allSquares (ts : List Tagged) (f : ∀ t : Tagged, SquareTag t) :=
  ts.flatMap (fun t => squareList t (f t))

theorem squareSize (t : Tagged) (f : SquareTag t) :
    ((squareList t f).length : Int) = t.1.graph.D := by
  simp only [squareList,gatherSize,Line.D]
  apply congrArg s; funext i; apply congrArg s; funext j
  unfold Line.opposite
  split <;> simp

theorem allSquareSize (ts : List Tagged) (f : ∀ t : Tagged, SquareTag t) :
    ((allSquares ts f).length : Int) = opposites (models ts) := by
  induction ts with
  | nil => simp [models,opposites,allSquares]
  | cons t ts ih =>
    simp only [models,allSquares,opposites,List.flatMap_cons,List.map_cons,List.sum_cons,
      List.length_append,Int.natCast_add,squareSize] at ih ⊢
    omega

theorem squareCapacity (xs : List Marked) (ts : List Tagged) (f : ∀ t : Tagged, SquareTag t)
    (hu : (allSquares ts f).Nodup)
    (tw : ∀ z ∈ allSquares ts f, TwoOn xs z.1) :
    opposites (models ts) ≤ 132*((weights xs).multi.toNat : Int) := by
  have sub : allSquares ts f ⊆ slots (paths multiTest (weights xs) 4) 132 := by
    intro z hz
    obtain ⟨a,ha,b,hb,ne,ea,eb⟩ := tw z hz
    have hh := twoRecords _ a b ha hb ne (ea.trans eb.symm) 4
    rw [ea] at hh
    exact List.mem_flatMap.mpr ⟨z.1,hh,List.mem_map.mpr ⟨z.2,List.mem_finRange _,rfl⟩⟩
  have h := hu.length_le_of_subset sub
  rw [slotSize] at h
  have hv := (pathSizes (weights xs) 4).2.1
  rw [← allSquareSize ts f]
  omega

theorem fromSquares (xs : List Marked) (unique : (records xs).Nodup)
    (ts : List Tagged) (fits : (models ts).map Model.p = layout (radii xs))
    (vUnique : (allV ts).Nodup)
    (vRange : allV ts ⊆ slots (paths rankOnly (weights xs) 3) 3)
    (cover : slots (paths blank (weights xs).present.up 5) 2 ⊆ allP ts)
    (tUnique : (allT ts).Nodup)
    (localData : ∀ t ∈ ts, Nonempty (Incidence xs t))
    (f : ∀ t : Tagged, SquareTag t)
    (hu : (allSquares ts f).Nodup)
    (tw : ∀ z ∈ allSquares ts f, TwoOn xs z.1) :
    5147 ≤ (records xs).length ∧
    ((records xs).length ≤ 5150 → 67 ≤ (weights xs).multi.toNat ∧ (weights xs).multi.toNat ≤ 77) ∧
    ((∀ r ∈ radii xs, Radius.Restricted r) → 5149 ≤ (records xs).length) := by
  obtain ⟨hv,hp,ht⟩ := sizes ts
  rw [fits] at hv
  refine squareBound xs unique (models ts) fits ?_ ?_ ?_ (squareCapacity xs ts f hu tw)
  · have h := vUnique.length_le_of_subset vRange
    rw [slotSize] at h
    have h3 := (pathSizes (weights xs) 3).2.2
    rw [Cube.triples] at h3
    omega
  · have h := (noDup _ (distinct blank (weights xs).present.up 5) 2).length_le_of_subset cover
    rw [slotSize] at h
    have h5 := (pathSizes (weights xs).present.up 5).1
    unfold Cube.missed
    omega
  · have h := tUnique.length_le_of_subset (rangeOfTwo xs ts (allWitnesses xs ts localData))
    rw [slotSize] at h
    have h4 := (pathSizes (weights xs) 4).2.1
    omega
#print axioms fromSquares
end LinkSlots
namespace TripleCharge
open Shadow37 Collision37 LinkBound LinkSlots RadiusMoment
set_option maxHeartbeats 1500000

def three (v _k : Int) := decide (3 ≤ v)

theorem surplus {n : Nat} (x : Cube n) (k : Int) (h : x.layer k 6) :
    x.present.mass + x.multi + ((paths three x k).length : Int) ≤ x.mass := by
  induction x generalizing k with
  | leaf v =>
    simp only [Cube.layer] at h
    simp [Cube.present,Cube.mass,Cube.multi,paths,three]
    split <;> split <;> split <;> simp_all <;> omega
  | fork a b ia ib =>
    simp only [Cube.layer] at h
    have := ia k h.1
    have := ib (k-1) h.2
    simp only [Cube.present,Cube.mass,Cube.multi,paths,List.length_append,List.length_map]
    omega

theorem threeRecords {n : Nat} (xs : List (Ticket n)) (a b c : Ticket n)
    (ha : a ∈ xs) (hb : b ∈ xs) (hc : c ∈ xs)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (same : trace a = trace b) (other : trace a = trace c)
    (k : Int) : trace a ∈ paths three (Ticket.hist n xs) k := by
  induction n generalizing k with
  | zero =>
    have h : [a,b,c].Nodup := by simp [ab,ac,bc]
    have sub : [a,b,c] ⊆ xs := by
      intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have le := h.length_le_of_subset sub
    have hh : (3 : Int) ≤ xs.length := by simp at le; omega
    cases a
    simp [trace,paths,Ticket.hist,three,hh]
  | succ n ih =>
    cases a with | bit u a =>
      cases b with | bit v b =>
        cases c with | bit w c =>
          obtain ⟨rfl,he⟩ := List.cons.inj same
          obtain ⟨rfl,hf⟩ := List.cons.inj other
          have aa := (Ticket.memSide u xs a).mpr ha
          have bb := (Ticket.memSide u xs b).mpr hb
          have cc := (Ticket.memSide u xs c).mpr hc
          have recu := ih _ a b c aa bb cc (fun h => ab (by rw [h]))
            (fun h => ac (by rw [h])) (fun h => bc (by rw [h])) he hf
          cases u
          · rw [Ticket.hist, paths]
            exact List.mem_append_left _ (List.mem_map.mpr ⟨_,recu k,rfl⟩)
          · rw [Ticket.hist, paths]
            exact List.mem_append_right _ (List.mem_map.mpr ⟨_,recu (k-1),rfl⟩)
theorem triangleThree {xs : List Marked} {t : Tagged} (h : Incidence xs t)
    (i j k : Fin t.1.p.m) (ij : t.1.graph.a i j = 1)
    (ik : t.1.graph.a i k = 1) (jk : t.1.graph.a j k = 1) :
    (t.2.triangle i j k).1 ∈ paths three (weights xs) 4 := by
  have neq (u v : Fin t.1.p.m) (e : t.1.graph.a u v = 1) : u ≠ v := by
    rintro rfl
    rw [t.1.graph.loopless] at e
    contradiction
  have ns := h.noStar i j k
  have no := fun v => ns v (neq _ _ ij) (neq _ _ ik) (neq _ _ jk)
  obtain ⟨b,hb,bi,bj,eb⟩ := h.meet i j ij
  obtain ⟨c,hc,ci,ck,ec⟩ := h.meet i k ik
  obtain ⟨d,hd,dj,dk,ed⟩ := h.meet j k jk
  have bc : b ≠ c := by rintro rfl; exact no _ bi bj ck
  have bd : h.decode b ≠ h.decode d := fun e => no _ bi bj (e.symm ▸ dk)
  have cd : h.decode c ≠ h.decode d := fun e => no _ ci (e.symm ▸ dj) ck
  rw [h.label i j k ij ik jk]
  have unions (v : Graph37.V) :
      (h.ends k v → h.ends i v ∨ h.ends j v) ∧
      (h.ends j v → h.ends i v ∨ h.ends k v) ∧
      (h.ends i v → h.ends j v ∨ h.ends k v) := by
    have left : h.ends k v → h.ends i v ∨ h.ends j v := by
      intro hv
      rcases h.two k _ _ v ck dk hv cd with rfl | rfl
      · exact Or.inl ci
      · exact Or.inr dj
    have right : h.ends j v → h.ends i v ∨ h.ends k v := by
      intro hv
      rcases h.two j _ _ v bj dj hv bd with rfl | rfl
      · exact Or.inl bi
      · exact Or.inr dk
    have mid : h.decode b ≠ h.decode c := fun e => no _ bi bj (e.symm ▸ ck)
    refine ⟨left,right,?_⟩
    intro hv
    rcases h.two i _ _ v bi ci hv mid with rfl | rfl
    · exact Or.inl bj
    · exact Or.inr ck
  rw [← eb]
  refine threeRecords _ b c d hb hc hd bc (fun e => bd (congrArg h.decode e))
    (fun e => cd (congrArg h.decode e)) ?_ ?_ 4
  · rw [eb,ec]
    unfold fourPath
    apply congrArg (fun f : Graph37.V → Bool => (List.finRange 37).map f)
    funext v
    have := unions v
    grind
  · rw [eb,ed]
    unfold fourPath
    apply congrArg (fun f : Graph37.V → Bool => (List.finRange 37).map f)
    funext v
    have := unions v
    grind

theorem allThree (xs : List Marked) (ts : List Tagged)
    (h : ∀ t ∈ ts, Nonempty (Incidence xs t)) :
    ∀ z ∈ allT ts, z.1 ∈ paths three (weights xs) 4 := by
  intro z hz
  obtain ⟨t,ht,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hz
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hi
  obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp hj
  split at hk
  · rename_i e
    obtain rfl := List.mem_singleton.mp hk
    obtain ⟨hts⟩ := h t ht
    apply triangleThree hts i j k
    all_goals
      have a := t.1.graph.binary i j
      have b := t.1.graph.binary i k
      have c := t.1.graph.binary j k
      grind
  · simp at hk

def J (xs : List Marked) := (paths three (weights xs) 4).length
def H (xs : List Marked) := (weights xs).multi.toNat

theorem triangleCap (xs : List Marked) (ts : List Tagged)
    (hu : (allT ts).Nodup) (h : ∀ t ∈ ts, Nonempty (Incidence xs t)) :
    triples (models ts) ≤ 24*(J xs : Int) := by
  have sub : allT ts ⊆ slots (paths three (weights xs) 4) 24 := by
    intro z hz
    exact List.mem_flatMap.mpr ⟨z.1,allThree xs ts h z hz,
      List.mem_map.mpr ⟨z.2,List.mem_finRange _,rfl⟩⟩
  have hv := hu.length_le_of_subset sub
  rw [slotSize] at hv
  have ht := (sizes ts).2.2
  unfold J
  omega

open Radius
def flag (r : Radius) := if 998 ≤ r.Q then 1 else 0
theorem rounded (r : Radius) :
    6646680*flag r ≤ 864*r.G + 4990*r.Q ∧
    1670*r.Q ≤ 864*r.G + 2224440*flag r := by
  obtain ⟨cap, curve⟩ := r.basic
  have prod : r.Q*(1332-r.Q) + r.Q*r.Q = 1332*r.Q := by
    rw [← Nat.mul_add, Nat.sub_add_cancel cap, Nat.mul_comm]
  unfold flag
  split
  · have := Nat.mul_le_mul_right (1332-r.Q) (show 998 ≤ r.Q by omega)
    omega
  · have := Nat.mul_le_mul_left r.Q (show 334 ≤ 1332-r.Q by omega)
    omega

theorem sumRound (rs : List Radius) :
    6646680*total flag rs ≤ 864*total G rs + 4990*total Q rs ∧
    1670*total Q rs ≤ 864*total G rs + 2224440*total flag rs := by
  induction rs with
  | nil => simp [total]
  | cons r rs ih =>
    have h := rounded r
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem tradeOff (S W h j g E L : Nat) (cv : 435897 = L + E)
    (sh : 5*L ≤ 149*W + 6*7770) (mo : W + h + j ≤ S)
    (b : 4*E + g ≤ 34*23310 + 60*S + 24*j)
    (z : 20*E + 4*g ≤ 170*23310 + 280*S + 240*j + 1320*h) :
    4568760 + 5*g + 596*h + 476*j ≤ 896*S ∧
    4568760 + 4*g + 356*j ≤ 876*S + 724*h := by
  constructor
  · clear z; omega
  · clear b; omega

theorem cutoff (rs : List Radius) (S h j : Nat) (pq : total Q rs = 2*S)
    (low : 4568760 + 5*total G rs + 596*h + 476*j ≤ 896*S)
    (high : 4568760 + 4*total G rs + 356*j ≤ 876*S + 724*h) :
    5162 ≤ S ∧ (S ≤ 5162 → 76 ≤ h ∧ h ≤ 78 ∧ j ≤ 1) := by
  have hh := sumRound rs
  by_cases k : 8 ≤ total flag rs <;> by_cases mid : 77 ≤ h <;> omega
theorem totals (S H J G E M F : Nat) (U T D : Int)
    (size : M ≤ 3*7770) (cover : 2*(E : Int) ≤ U)
    (triangles : T ≤ 24*(J : Int)) (sq : D ≤ 132*(H : Int))
    (w : 5*F ≤ G)
    (h : 2*U + (G : Int) ≤ 34*M + 30*((2*S : Nat) : Int) + T)
    (z : 2*U + (G : Int) ≤ 34*M + 28*((2*S : Nat) : Int) + F + 2*T + 2*D) :
    4*E + G ≤ 34*23310 + 60*S + 24*J ∧
    20*E + 4*G ≤ 170*23310 + 280*S + 240*J + 1320*H := by
  constructor
  · clear z sq w; omega
  · clear h; omega

theorem auxMass (a b c : Int) (j : Nat) (x : 0 ≤ a) (y : 0 ≤ b) (z : a+b+(j:Int) ≤ c) : a.toNat+b.toNat+j ≤ c.toNat := by omega

theorem trade (xs : List Marked) (unique : (records xs).Nodup)
    (ys : List Model) (fits : ys.map Model.p = layout (radii xs))
    (size : total Profile.m (layout (radii xs)) ≤ 3*7770)
    (cover : 2*((weights xs).missed : Int) ≤ ordered ys)
    (triangles : triples ys ≤ 24*(J xs : Int))
    (sq : opposites ys ≤ 132*((weights xs).multi.toNat : Int)) :
    4568760 + 5*total G (radii xs) + 596*H xs + 476*J xs ≤ 896*(records xs).length ∧
    4568760 + 4*total G (radii xs) + 356*J xs ≤ 876*(records xs).length + 724*H xs := by
  obtain ⟨hq,hg⟩ := layoutTotals (radii xs)
  have hc := handshake xs
  have h := aggregate ys
  have z := sharpSum ys
  have w := layoutLoss (radii xs)
  rw [hg] at w
  rw [fits,hg,hq,hc] at h z
  obtain ⟨cv,sh,mo⟩ := Shadow37.Cube.count (weights xs) (valid xs unique)
  have mx : (weights xs).mass.toNat = (records xs).length := by
    rw [weights, Ticket.mass, Int.toNat_natCast]
  have extra := surplus (weights xs) 4 (valid xs unique)
  have nonneg := (Shadow37.Cube.indicator _ 4
    (Shadow37.Cube.witnesses _ 4 (valid xs unique)).1).2
  have pos := (Shadow37.Cube.witnesses _ 4 (valid xs unique)).2.1
  have mass : (weights xs).present.mass.toNat + H xs + J xs ≤ (records xs).length := by
    rw [← mx]
    exact auxMass _ _ _ _ nonneg pos extra
  obtain ⟨hb,hz⟩ := totals (records xs).length (H xs) (J xs)
    (total G (radii xs)) (weights xs).missed _ _ _ _ _ size cover triangles sq w h z
  exact tradeOff _ _ _ _ _ _ _ cv sh mass hb hz

theorem fromIncidences (xs : List Marked) (unique : (records xs).Nodup)
    (ts : List Tagged) (fits : (models ts).map Model.p = layout (radii xs))
    (vUnique : (allV ts).Nodup)
    (vRange : allV ts ⊆ slots (paths rankOnly (weights xs) 3) 3)
    (cover : slots (paths blank (weights xs).present.up 5) 2 ⊆ allP ts)
    (tUnique : (allT ts).Nodup)
    (localData : ∀ t ∈ ts, Nonempty (Incidence xs t))
    (f : ∀ t : Tagged, SquareTag t)
    (hu : (allSquares ts f).Nodup)
    (tw : ∀ z ∈ allSquares ts f, TwoOn xs z.1) :
    5162 ≤ (records xs).length ∧
    ((records xs).length ≤ 5162 → 76 ≤ H xs ∧ H xs ≤ 78 ∧ J xs ≤ 1) := by
  obtain ⟨hv,hp,ht⟩ := sizes ts
  rw [fits] at hv
  have size : total Profile.m (layout (radii xs)) ≤ 3*7770 := by
    have h := vUnique.length_le_of_subset vRange
    rw [slotSize] at h
    have h3 := (pathSizes (weights xs) 3).2.2
    rw [Cube.triples] at h3
    omega
  have cv : 2*((weights xs).missed : Int) ≤ ordered (models ts) := by
    have h := (noDup _ (distinct blank (weights xs).present.up 5) 2).length_le_of_subset cover
    rw [slotSize] at h
    have h5 := (pathSizes (weights xs).present.up 5).1
    unfold Cube.missed
    omega
  obtain ⟨lo,hi⟩ := trade xs unique _ fits size cv (triangleCap xs ts tUnique localData)
    (squareCapacity xs ts f hu tw)
  exact cutoff _ _ _ _ (handshake xs) lo hi

#print axioms fromIncidences
end TripleCharge
namespace HullLoss827
set_option maxHeartbeats 2000000
variable {α β : Type}

def tot (xs : List α) (f : α → Int) := (xs.map f).sum
theorem exchange (xs : List α) (ys : List β) (f : α → β → Int) :
    tot xs (fun x => tot ys (f x)) = tot ys (fun y => tot xs (fun x => f x y)) := by
  induction xs with
  | nil => induction ys with
    | nil => rfl
    | cons b ys ih => simp only [tot,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] at *; omega
  | cons a xs ih =>
    simp only [tot,List.map_cons,List.sum_cons] at *
    rw [ih]
    clear ih
    induction ys <;> simp_all <;> omega

theorem mono (xs : List α) (f g : α → Int) (h : ∀ a ∈ xs, f a ≤ g a) :
    tot xs f ≤ tot xs g := by
  induction xs with
  | nil => simp [tot]
  | cons a xs ih =>
    have u := h a (by simp)
    have v := ih (fun b hb => h b (by simp [hb]))
    simp only [tot,List.map_cons,List.sum_cons] at *
    omega

theorem linearSum (xs : List α) (f g : α → Int) (a b : Int) :
    tot xs (fun x => a*f x + b*g x) = a*tot xs f+b*tot xs g := by
  induction xs <;> simp_all [tot] <;> grind
theorem scale (xs : List α) (f : α → Int) (a : Int) :
    tot xs (fun x => a*f x) = a*tot xs f := by
  induction xs <;> simp_all [tot] <;> grind

theorem descending (xs : List Int)
    (s : (xs.zip xs.tail).all (fun x => x.1 ≥ x.2) = true) :
    xs.Pairwise (· ≥ ·) := by
  match xs with
  | [] | [_] => simp
  | a::b::cs =>
    change ((a,b)::((b::cs).zip cs)).all _ = true at s
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at s
    have h := descending (b::cs) s.2
    refine List.pairwise_cons.mpr ⟨?_,h⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact s.1
    have := (List.pairwise_cons.mp h).1 x hx
    omega

theorem select (xs : List α) (w : α → Int) (f : α → Bool)
    (s : (xs.map w).Pairwise (· ≥ ·)) :
    tot xs (fun x => if f x then w x else 0) ≤
      ((xs.map w).take (xs.filter f).length).sum := by
  induction xs with
  | nil => simp [tot]
  | cons a xs ih =>
    simp only [List.map_cons,List.pairwise_cons] at s
    specialize ih s.2
    by_cases h : f a = true
    · simpa [tot,List.filter_cons,h] using Int.add_le_add_right ih (w a)
    simp only [tot,List.map_cons,List.sum_cons,List.filter_cons,h,Bool.false_eq_true,if_false,Int.zero_add] at *
    cases he : (xs.filter f).length with
    | zero => simp [he] at *; assumption
    | succ n =>
      have lt : n < (xs.map w).length := by
        have := List.length_filter_le f xs
        simp; omega
      have hw := s.1 _ (List.getElem_mem lt)
      rw [he,List.take_succ_eq_append_getElem lt, List.sum_append] at ih
      simp only [List.take_succ_cons,List.sum_cons,List.sum_nil] at *
      omega

structure Fan (α β : Type) where
  sites : List α
  radii : List β
  w : α → Int
  mult : α → Int
  m : β → Int
  q : β → Int
  h : β → Int
  g : β → Int
  e : β → Int
  deg : β → α → Nat

namespace Fan
variable (a : Fan α β)
def active (r : β) (x : α) := decide (a.deg r x ≠ 1)
def loss := tot a.radii (fun r => a.g r - a.e r)
def weighted := tot a.sites (fun x => a.w x * a.mult x)
def hits := tot a.sites a.mult
def debit (A : Int) := tot a.sites (fun x => (A-a.w x)*a.mult x)

structure Valid (p : Nat) : Prop where
  order : a.sites.map a.w = slots p ∨ ∀ x ∈ a.sites, a.w x = 0
  singles : ∀ x ∈ a.sites, ((a.radii.filter (fun r => a.deg r x == 1)).length : Int)
    + 2*a.mult x = 35
  counts : ∀ r ∈ a.radii, ((a.sites.filter (a.active r)).length : Int) = a.q r + a.h r
  row : ∀ r ∈ a.radii, 0 ≤ a.q r ∧ 0 ≤ a.h r ∧ 2*a.m r = 36+a.q r-a.h r ∧
    a.q r+a.h r ≤ 36 ∧ a.e r ≤ 2*a.q r ∧ a.e r ≤ 36-a.q r-a.h r ∧
    a.g r+2*a.m r*a.m r+a.e r=36*a.m r+36*a.q r

theorem col (x : α) (rs : List β) :
    tot rs (fun r => if a.active r x then a.w x else 0) =
    (rs.length - ((rs.filter (fun r => a.deg r x == 1)).length : Int))*a.w x := by
  induction rs with
  | nil => simp [tot]
  | cons r rs ih =>
    by_cases h : a.deg r x = 1 <;> simp [tot,active,h] at * <;> grind
theorem localSum {p : Nat} (hc : check p = true) (v : a.Valid p) (r : β) (hr : r ∈ a.radii) :
    tot a.sites (fun x => if a.active r x then a.w x else 0) ≤
      (2*(p:Int))*(a.g r-a.e r) := by
  obtain ⟨i,j,k,l,m,n,o⟩ := v.row r hr
  have b := localBound p hc _ _ _ _ _ i j k l m n o
  rw [← v.counts r hr, Int.toNat_natCast] at b
  rw [show 2*(p:Int)*(a.g r-a.e r) = p*(2*(a.g r-a.e r)) by grind]
  rcases v.order with h|h
  · have s : (a.sites.map a.w).Pairwise (· ≥ ·) := by
      rw [h]; apply descending
      simp only [check,Bool.and_eq_true] at hc
      exact hc.1.2
    have t := select a.sites a.w (a.active r) s
    rw [h] at t
    exact Int.le_trans t b
  · have nonneg : 0 ≤ a.g r-a.e r := by
      have prod := Int.mul_nonneg i j
      have id : 2*(a.g r-a.e r) = (a.q r+a.h r)*(36-a.q r-a.h r) +
          4*(a.q r*a.h r) - 4*a.e r := by grind
      have aux : 4*a.e r ≤ (a.q r+a.h r)*(36-a.q r-a.h r) := by
        by_cases z : 4 ≤ a.q r+a.h r
        · have zz := Int.mul_le_mul_of_nonneg_right z (show 0 ≤ 36-a.q r-a.h r by omega)
          omega
        · have zz := Int.mul_le_mul_of_nonneg_left (show 8 ≤ 36-a.q r-a.h r by omega)
            (show 0 ≤ a.q r+a.h r by omega)
          omega
      omega
    have z : tot a.sites (fun x => if a.active r x then a.w x else 0) = 0 := by
      generalize a.sites = xs at h ⊢
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        specialize ih (fun y hy => h y (by simp [hy]))
        simp only [tot,List.map_cons,List.sum_cons] at *
        simp [h x (by simp),ih]
    rw [z]
    exact Int.mul_nonneg (by omega) (by omega)

theorem equalSum (xs : List α) (f g : α → Int) (h : ∀ x ∈ xs, f x = g x) :
    tot xs f = tot xs g := by
  unfold tot
  rw [List.map_congr_left h]

theorem aggregate {p : Nat} (hc : check p = true) (v : a.Valid p) :
    a.weighted ≤ p*a.loss := by
  have zero : tot a.sites a.w = 0 := by
    rcases v.order with h|h
    · unfold tot; rw [h]
      simp only [check,Bool.and_eq_true,beq_iff_eq] at hc
      exact hc.1.1.1.2
    · rw [equalSum _ _ (fun _ => 0) h]
      generalize a.sites = xs
      induction xs <;> simp_all only [tot,List.map_nil,List.sum_nil,List.map_cons,List.sum_cons,Int.zero_add]
  have z := mono a.radii _ _ (a.localSum hc v)
  rw [exchange a.radii a.sites (fun r x => if a.active r x then a.w x else 0),
    scale a.radii (fun r => a.g r-a.e r) (2*p)] at z
  have eq := equalSum a.sites
    (fun x => tot a.radii (fun r => if a.active r x then a.w x else 0))
    (fun x => ((a.radii.length:Int)-35)*a.w x + 2*(a.w x*a.mult x))
    (by
      intro x hx
      rw [a.col]
      have h := v.singles x hx
      grind)
  rw [eq,linearSum _ a.w (fun x => a.w x*a.mult x),zero,Int.mul_zero,Int.zero_add] at z
  change 2*a.weighted ≤ 2*p*a.loss at z
  rw [Int.mul_assoc] at z
  omega

theorem balance (A : Int) : A*a.hits = a.weighted + a.debit A := by
  unfold hits weighted debit
  have h := linearSum a.sites a.mult (fun x => a.w x*a.mult x) A (-1)
  have e := equalSum a.sites (fun x => (A-a.w x)*a.mult x)
    (fun x => A*a.mult x + (-1)*(a.w x*a.mult x)) (by intros; grind)
  rw [e,h]
  omega
end Fan

theorem many (xs : List (Fan α β)) (p : Nat) (hc : check p = true)
    (valid : ∀ a ∈ xs, a.Valid p) :
    peak p * tot xs Fan.hits ≤ p * tot xs Fan.loss + tot xs (fun a => a.debit (peak p)) := by
  have h := mono xs (fun a => peak p * a.hits)
      (fun a => (p:Int)*a.loss + 1*a.debit (peak p)) (by
    intro a ha
    rw [a.balance]
    have := a.aggregate hc (valid a ha)
    omega)
  rw [scale,linearSum xs Fan.loss (fun a => a.debit (peak p)),Int.one_mul] at h
  exact h
end HullLoss827

namespace Plane827
open Lean.Grind
set_option maxHeartbeats 3000000
variable {K : Type} [Field K] [IsCharP K 0]
theorem conic (x y b c r : K) (u v : Pt K)
    (h : on3 (x,y) (b,c) (1,0) u r) (j : on3 (x,y) (b,c) (-1,0) v r)
    (s : balanced u v (x,y) (b,c)) :
    b*c*(x*x-y*y-1) = x*y*(b*b-c*c-1) := by
  simp only [on3,d,balanced] at *
  grind

theorem chart (x y b c t L : K) (n : b*c ≠ 0) (m : b*b-c*c-1 = L*(b*c))
    (q : b*c*(x*x-y*y-1) = x*y*(b*b-c*c-1)) (h : t*(t+L)=1) :
    (x+t*y)*(x-(t+L)*y)=1 := by
  have hh : x*x-y*y-1 = L*x*y := by grind
  grind

def area (a b c : Pt K) := (b.1-a.1)*(c.2-a.2)-(c.1-a.1)*(b.2-a.2)
theorem orientation (a b c : Pt K)
    (u : a.1*a.2=1) (v : b.1*b.2=1) (w : c.1*c.2=1) :
    a.1*b.1*c.1*area a b c = (b.1-a.1)*(c.1-a.1)*(c.1-b.1) := by
  unfold area
  grind

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
omit [IsCharP K 0] [Std.LawfulOrderLT K] in
theorem positive3 (x y z : K) (a : 0<x) (b : 0<y) (c : 0<z) : 0<x*y*z :=
  OrderedRing.mul_pos (OrderedRing.mul_pos a b) c
theorem between (a b c : Pt K)
    (u : a.1*a.2=1) (v : b.1*b.2=1) (w : c.1*c.2=1)
    (i : 0<a.1) (j : a.1<b.1) (k : b.1<c.1) : 0 < area a b c := by
  have h := orientation a b c u v w
  have hp := positive3 (b.1-a.1) (c.1-a.1) (c.1-b.1) (by grind) (by grind) (by grind)
  have hc := positive3 a.1 b.1 c.1 i (by grind) (by grind)
  have r := OrderedRing.mul_pos_iff.mp (h.symm ▸ hp : 0 < a.1*b.1*c.1*area a b c)
  grind

theorem across (a b t : Pt K)
    (u : a.1*a.2=1) (v : b.1*b.2=1) (w : t.1*t.2=1)
    (i : 0<a.1) (j : a.1<b.1) (k : t.1<0) : area t a b < 0 := by
  have h := orientation t a b w u v
  have hp := positive3 (a.1-t.1) (b.1-t.1) (b.1-a.1) (by grind) (by grind) (by grind)
  have hc := positive3 (-t.1) a.1 b.1 (by grind) i (by grind)
  have z : t.1*a.1*b.1 < 0 := by grind
  have r := OrderedRing.mul_pos_iff.mp (h.symm ▸ hp : 0 < t.1*a.1*b.1*area t a b)
  grind

def lin (s : Pt K) (a : Pt K) := s.1*a.1+s.2*a.2

theorem middle (a b c t s : Pt K)
    (u : a.1*a.2=1) (v : b.1*b.2=1) (w : c.1*c.2=1) (r : t.1*t.2=1)
    (i : 0<a.1) (j : a.1<b.1) (k : b.1<c.1) (l : t.1<0)
    (ha : lin s a < lin s b) (hc : lin s c < lin s b) (ht : lin s t < lin s b) : False := by
  have A := across b c t v w r (by grind) k l
  have C := across a b t u v r i j l
  have T := between a b c u v w i j k
  have eq : (-area t b c)*(lin s b-lin s a) + (-area t a b)*(lin s b-lin s c) +
      area a b c*(lin s b-lin s t) = 0 := by
    clear u v w r i j k l ha hc ht A C T
    unfold area lin
    grind
  have p := OrderedRing.mul_pos (show 0 < -area t b c by grind) (show 0 < lin s b-lin s a by grind)
  have q := OrderedRing.mul_pos (show 0 < -area t a b by grind) (show 0 < lin s b-lin s c by grind)
  have z := OrderedRing.mul_pos T (show 0 < lin s b-lin s t by grind)
  grind

theorem branch (xs : List (Pt K)) (t : Pt K) (nt : t.1<0) (rt : t.1*t.2=1)
    (sorted : xs.Pairwise (fun a b => a.1 < b.1))
    (ok : ∀ a ∈ xs, 0<a.1 ∧ a.1*a.2=1 ∧ ∃ s, lin s t < lin s a ∧
      ∀ b ∈ xs, b ≠ a → lin s b < lin s a) : xs.length ≤ 2 := by
  match xs with
  | [] | [_] | [_,_] => simp
  | a::b::c::ys =>
    simp only [List.pairwise_cons] at sorted
    have j := sorted.1 b (by simp)
    have k := sorted.2.1 c (by simp)
    obtain ⟨i,u,_⟩ := ok a (by simp)
    obtain ⟨_,v,s,ht,hs⟩ := ok b (by simp)
    obtain ⟨_,w,_⟩ := ok c (by simp)
    exact False.elim (middle a b c t s u v w rt i j k nt
      (hs a (by simp) (by grind)) (hs c (by simp) (by grind)) ht)

def chartPt (t L : K) (a : Pt K) : Pt K := (a.1+t*a.2, a.1-(t+L)*a.2)
theorem transfer (t L : K) (root : t*(t+L)=1) (s : Pt K) :
    ∃ r : Pt K, ∀ a, lin r (chartPt t L a) = lin s a := by
  have ht : 2*t+L ≠ 0 := by
    intro h
    have hp : t*(-t)=1 := by grind
    have hpos := OrderedRing.mul_pos_iff.mp (show 0<t*(-t) by grind)
    grind
  obtain ⟨u,v,i,j⟩ := solve 1 1 t (-(t+L)) s.1 s.2 (by grind)
  refine ⟨(u,v),fun a => ?_⟩
  simp only [lin,chartPt]
  grind

theorem chartExists (L : K) (root : ∀ z : K, 0 < z → ∃ w, w*w=z) :
    ∃ t, t*(t+L)=1 := by
  have pos : 0 < L*L+4 := by
    by_cases h : L=0
    · have h0 : L*L=0 := by grind
      rw [h0]; grind
    have hh := OrderedRing.mul_pos_iff.mpr (show 0<L ∧ 0<L ∨ L<0 ∧ L<0 by grind)
    grind
  obtain ⟨w,hw⟩ := root _ pos
  exact ⟨(w-L)/2,by grind⟩

theorem regular (x y b c : K) (nx : x ≠ 0) (ny : y ≠ 0) (nc : c ≠ 0)
    (h : b*c*(x*x-y*y-1) = x*y*(b*b-c*c-1)) : b*c ≠ 0 := by
  intro z
  have b0 : b=0 := by grind
  have hc : c*c = -1 := by grind
  have hh := OrderedRing.mul_pos_iff.mpr (show 0<c ∧ 0<c ∨ c<0 ∧ c<0 by grind)
  grind

theorem commonChart (b c : K) (nc : c ≠ 0)
    (root : ∀ z : K, 0 < z → ∃ w, w*w=z)
    (witness : ∃ x y : K, x ≠ 0 ∧ y ≠ 0 ∧
        b*c*(x*x-y*y-1) = x*y*(b*b-c*c-1)) :
    ∃ t L : K, t*(t+L)=1 ∧ ∀ x y : K,
      b*c*(x*x-y*y-1) = x*y*(b*b-c*c-1) →
      (chartPt t L (x,y)).1*(chartPt t L (x,y)).2 = 1 := by
  obtain ⟨x,y,hx,hy,h⟩ := witness
  have n := regular x y b c hx hy nc h
  let L := (b*b-c*c-1)/(b*c)
  have m : b*b-c*c-1 = L*(b*c) := by unfold L; grind
  obtain ⟨t,ht⟩ := chartExists L root
  exact ⟨t,L,ht,fun i j q => chart i j b c t L n m q ht⟩

/-- Both branches are listed with positive first coordinate, reflecting
the negative branch and its supporting functionals through the origin. -/
def BranchData (xs : List (Pt K)) : Prop :=
  xs.Pairwise (fun a b => a.1 < b.1) ∧
  ∀ a ∈ xs, 0<a.1 ∧ a.1*a.2=1 ∧ ∃ s, lin s (-1,-1) < lin s a ∧
    ∀ b ∈ xs, b ≠ a → lin s b < lin s a

theorem apexCount (pos neg : List (Pt K)) (k inner apices : Nat)
    (hp : BranchData pos) (hn : BranchData neg)
    (size : apices+4 ≤ pos.length+neg.length+inner)
    (capacity : k+inner ≤ 37) : apices ≤ 37-k := by
  have p := branch pos (-1,-1) (by simp only; grind) (by simp only; grind) hp.1 hp.2
  have n := branch neg (-1,-1) (by simp only; grind) (by simp only; grind) hn.1 hn.2
  omega
#print axioms conic
#print axioms transfer
#print axioms commonChart
#print axioms apexCount
end Plane827


namespace Angle827
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 0] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
abbrev View (K : Type) := Bool × K
def side (x : View K) : K := if x.1 then 1 else -1
def turn (x : View K) : K := if x.1 then x.2 else -x.2
def score (x : View K) := side x - 2*turn x
def mates (x y : View K) : Prop :=
  (x.1=y.1 ∧ x.2+y.2=1) ∨ (x.1≠y.1 ∧ x.2=y.2)
theorem cancel (x y : View K) (h : mates x y) : score x + score y = 0 := by
  unfold score side turn mates at *
  grind
theorem single (x : View K) (h : 0 < x.2 ∧ x.2 < 1) : score x < 1 := by
  unfold score side turn
  grind

def addAll {α : Type} (f : α → K) : List α → K
  | [] => 0
  | a::xs => f a + addAll f xs

theorem singleSum (xs : List (View K)) (ne : xs ≠ [])
    (ok : ∀ x ∈ xs, 0<x.2 ∧ x.2<1) :
    addAll score xs < (xs.length : K) := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    have u := single a (ok a (by simp))
    rw [addAll,List.length_cons,Semiring.natCast_succ]
    by_cases h : xs = []
    · subst xs; rw [addAll,List.length_nil,Semiring.natCast_zero]; grind
    · have := ih h (fun x hx => ok x (by simp [hx]))
      grind

def terms (pairs : List (View K × View K)) (f : View K → K) :=
  addAll (fun z => f z.1 + f z.2) pairs

theorem pairSum (ps : List (View K × View K)) (ok : ∀ p ∈ ps, mates p.1 p.2) :
    terms ps side - 2*terms ps turn = 0 := by
  unfold terms
  induction ps with
  | nil => simp only [addAll]; grind
  | cons p ps ih =>
    have c := cancel _ _ (ok p (by simp))
    specialize ih (fun x hx => ok x (by simp [hx]))
    unfold score at c
    simp only [addAll]
    grind

theorem scoreSum (xs : List (View K)) :
    addAll score xs = addAll side xs - 2*addAll turn xs := by
  induction xs <;> simp only [addAll,score] at * <;> grind

structure Data (K : Type) [Field K] [LE K] [LT K] (k d M s : Nat) where
  singles : List (View K)
  pairs : List (View K × View K)
  nonempty : singles ≠ []
  size : singles.length + 2*s = 35*k
  frequency : pairs.length = s
  bounded : ∀ x ∈ singles, 0<x.2 ∧ x.2<1
  paired : ∀ p ∈ pairs, mates p.1 p.2
  ends : K
  polygon : ends + (d-1:K)*((k:K)-2) = (k:K)*(d-1:K)
  sides : addAll side singles + terms pairs side =
    (k:K)*(k-2*(d:K))+(37-(k:K))*k-2*(M:K)
  angles : addAll turn singles + terms pairs turn =
    (k:K)-2-ends+(37-(k:K))*2*d-2*(M:K)

theorem strict {k d M s : Nat} (hi : k ≤ 37) (a : Data K k d M s) :
    35*k+2*M < 35*k-2*s+2*(72-k)*d := by
  have one := singleSum a.singles a.nonempty a.bounded
  rw [scoreSum] at one
  have two := pairSum a.pairs a.paired
  have poly := a.polygon
  have sides := a.sides
  have angles := a.angles
  have h : 35*k+2*M+2*k*d < a.singles.length+144*d := by
    apply OrderedRing.lt_of_natCast_lt_natCast (R := K)
    simp only [Semiring.natCast_add, Semiring.natCast_mul]
    grind
  have sz := a.size
  have hh : 2*(72-k)*d+2*k*d = 144*d := by
    rw [← Nat.add_mul,← Nat.mul_add,Nat.sub_add_cancel (by omega)]
  omega
#print axioms strict
end Angle827


namespace HullLoss827
set_option maxHeartbeats 2000000
variable {α β : Type}
def classes (p : Nat) := (weights p).zip (List.range 18).reverse

theorem gapBound (k d M s : Nat) (hk : k ≤ 37) (cap : s ≤ 17*k)
    (strict : 35*k+2*M < 35*k-2*s+2*(72-k)*d) :
    (s:Int) ≤ capCost k d := by
  unfold capCost
  rw [Nat.mul_assoc] at strict
  omega

structure Partition (K : Type) [Lean.Grind.Field K] [LE K] [LT K]
    (xs : List (Fan α β)) (k p : Nat) where
  counts : Nat → Nat
  right : Nat → Nat
  inside : Nat
  maxInside : inside ≤ 17*36*(37-k)
  split : tot xs (fun a => a.debit (peak p)) = peak p*inside +
    tot (classes p) (fun u => 2*(peak p-u.1)*(counts (u.2+1):Int))
  chords : ∀ u ∈ classes p, u.1 ≠ peak p →
    counts (u.2+1) ≤ 17*k ∧
    Nonempty (Angle827.Data K k (u.2+1) (right (u.2+1)) (counts (u.2+1)))

theorem weightedBound {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] (k : Nat) (lo : 23 ≤ k) (hi : k ≤ 37) (xs : List (Fan α β))
    (valid : ∀ a ∈ xs, a.Valid (profile k)) (z : Partition K xs k (profile k)) :
    peak (profile k) * tot xs Fan.hits ≤ profile k * tot xs Fan.loss + cost k := by
  have hc : check (profile k) = true := by
    have h := List.all_eq_true.mp certificate (k-23) (List.mem_range.mpr (by omega))
    simpa only [show 23+(k-23)=k by omega] using h
  have b := many xs _ hc valid
  rw [z.split] at b
  let p := profile k
  have nonneg : 0 ≤ peak p := by
    have bound : 2 ≤ profile k ∧ profile k ≤ 18 := by
      have h : (List.range 15).all (fun i => decide (2 ≤ profile (23+i) ∧ profile (23+i) ≤ 18)) = true := by decide
      have g := List.all_eq_true.mp h (k-23) (List.mem_range.mpr (by omega))
      simpa only [show 23+(k-23)=k by omega,decide_eq_true_eq] using g
    unfold peak
    split
    · decide
    · unfold p; exact Int.mul_nonneg (by omega) (by omega)
  have inside := Int.mul_le_mul_of_nonneg_left
    (show (z.inside:Int) ≤ 17*36*((37-k : Nat):Int) by have := z.maxInside; omega) nonneg
  rw [← Int.mul_assoc,← Int.mul_assoc] at inside
  have h := mono (classes p)
    (fun u => 2*(peak p-u.1)*(z.counts (u.2+1):Int))
    (fun u => 2*(peak p-u.1)*(capCost k (u.2+1):Int)) (by
      intro u hu
      by_cases eq : u.1 = peak p
      · simp [eq]
      have m := List.of_mem_zip hu
      have hw : u.1 ≤ peak p := by
        unfold check at hc
        simp only [Bool.and_eq_true] at hc
        have hmem : u.1 ∈ slots p := List.mem_flatMap.mpr ⟨u.1,m.1,by simp⟩
        exact of_decide_eq_true (List.all_eq_true.mp hc.1.1.2 _ hmem)
      obtain ⟨c,⟨s⟩⟩ := z.chords u hu eq
      exact Int.mul_le_mul_of_nonneg_left (gapBound _ _ _ _ hi c (Angle827.strict hi s)) (by omega))
  apply Int.le_trans b
  exact Int.add_le_add (Int.le_refl _) (Int.add_le_add inside h)
#print axioms weightedBound
end HullLoss827

namespace TripleCharge
open Shadow37 Collision37 LinkBound LinkSlots RadiusMoment Plane827
set_option maxHeartbeats 2000000

def Charts (K : Type) [Lean.Grind.Field K] [LE K] [LT K]
    (k : Nat) (ts : List Tagged) (f : ∀ t : Tagged, SquareTag t) : Prop :=
  ∀ z ∈ allSquares ts f, ∃ (pos neg : List (Pt K)) (inner apices : Nat),
      z.2.val < 4*apices ∧ BranchData pos ∧ BranchData neg ∧
      apices+4 ≤ pos.length+neg.length+inner ∧ k+inner ≤ 37

theorem capacity {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] (k : Nat) (lo : 23 ≤ k)
    (xs : List Marked) (ts : List Tagged) (f : ∀ t : Tagged, SquareTag t)
    (hu : (allSquares ts f).Nodup)
    (tw : ∀ z ∈ allSquares ts f, TwoOn xs z.1)
    (charts : Charts K k ts f) :
    opposites (models ts) ≤ 56*((weights xs).multi.toNat : Int) := by
  let widen (p : Path × Fin 56) : Path × Fin 132 := (p.1,⟨p.2.val,by omega⟩)
  have sub : allSquares ts f ⊆ (slots (paths multiTest (weights xs) 4) 56).map widen := by
    intro z hz
    obtain ⟨pos,neg,i,n,r,hp,hn,size,cap⟩ := charts z hz
    have h := apexCount pos neg k i n hp hn size cap
    let idx : Fin 56 := ⟨z.2.val,by omega⟩
    refine List.mem_map.mpr ⟨(z.1,idx),?_,rfl⟩
    obtain ⟨a,ha,b,hb,ne,ea,eb⟩ := tw z hz
    have hh := twoRecords _ a b ha hb ne (ea.trans eb.symm) 4
    rw [ea] at hh
    exact List.mem_flatMap.mpr ⟨z.1,hh,List.mem_map.mpr ⟨idx,List.mem_finRange _,rfl⟩⟩
  have h := hu.length_le_of_subset sub
  rw [List.length_map,slotSize] at h
  have hv := (pathSizes (weights xs) 4).2.1
  rw [← allSquareSize ts f]
  omega

theorem usePrice (S E L W H J G F M : Nat) (U T D : Int)
    (cv : 435897 = L + E) (sh : 5*L ≤ 149*W + 6*7770)
    (mo : W + H + J ≤ S) (size : M ≤ 3*7770)
    (cover : 2*(E:Int) ≤ U) (tri : T ≤ 24*(J:Int)) (sq : D ≤ 56*(H:Int))
    (line : 2*U + G ≤ 34*M + 28*((2*S:Nat):Int) + F + 2*T + 2*D) :
    4568760 + 5*((G:Int)-F) ≤ 876*S := by
  have h := HullLoss827.price S E L W H J G F U T D
    (by omega) (by omega) (by omega) cover tri sq (by omega)
  omega

theorem sharpen (xs : List Marked) (unique : (records xs).Nodup)
    (ys : List Model) (fits : ys.map Model.p = layout (radii xs))
    (size : total Profile.m (layout (radii xs)) ≤ 3*7770)
    (cover : 2*((weights xs).missed : Int) ≤ ordered ys)
    (triangles : triples ys ≤ 24*(J xs : Int))
    (sq : opposites ys ≤ 56*((weights xs).multi.toNat : Int)) :
    4568760 + 5*((total Radius.G (radii xs):Int)-total Profile.e (layout (radii xs))) ≤
      876*((records xs).length:Int) := by
  obtain ⟨hq,hg⟩ := layoutTotals (radii xs)
  have hc := handshake xs
  have z := sharpSum ys
  rw [fits,hg,hq,hc] at z
  obtain ⟨cv,sh,mo⟩ := Shadow37.Cube.count (weights xs) (valid xs unique)
  have mx : (weights xs).mass.toNat = (records xs).length := by
    rw [weights, Ticket.mass, Int.toNat_natCast]
  have extra := surplus (weights xs) 4 (valid xs unique)
  have nonneg := (Shadow37.Cube.indicator _ 4
    (Shadow37.Cube.witnesses _ 4 (valid xs unique)).1).2
  have pos := (Shadow37.Cube.witnesses _ 4 (valid xs unique)).2.1
  have mass : (weights xs).present.mass.toNat + H xs + J xs ≤ (records xs).length := by
    rw [← mx]
    exact auxMass _ _ _ _ nonneg pos extra

  exact usePrice _ _ _ _ _ _ _ _ _ _ _ _ cv sh mass size cover triangles sq z

theorem fromFans {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] (xs : List Marked) (unique : (records xs).Nodup)
    (ts : List Tagged) (fits : (models ts).map Model.p = layout (radii xs))
    (vUnique : (allV ts).Nodup)
    (vRange : allV ts ⊆ slots (paths rankOnly (weights xs) 3) 3)
    (cover : slots (paths blank (weights xs).present.up 5) 2 ⊆ allP ts)
    (tUnique : (allT ts).Nodup)
    (localData : ∀ t ∈ ts, Nonempty (Incidence xs t))
    (f : ∀ t : Tagged, SquareTag t)
    (hu : (allSquares ts f).Nodup)
    (tw : ∀ z ∈ allSquares ts f, TwoOn xs z.1)
    (k : Nat) (lo : 23 ≤ k) (hi : k ≤ 37)
    (charts : Charts K k ts f)
    {α β : Type} (fs : List (HullLoss827.Fan α β))
    (v : ∀ a ∈ fs, a.Valid (HullLoss827.profile k))
    (part : HullLoss827.Partition K fs k (HullLoss827.profile k))
    (hits : HullLoss827.tot fs HullLoss827.Fan.hits = 2*((records xs).length:Int))
    (loss : HullLoss827.tot fs HullLoss827.Fan.loss =
      (total Radius.G (radii xs):Int)-total Profile.e (layout (radii xs))) :
    HullLoss827.floorBound k ≤ ((records xs).length:Int) := by
  obtain ⟨hv,hp,ht⟩ := sizes ts
  rw [fits] at hv
  have size : total Profile.m (layout (radii xs)) ≤ 3*7770 := by
    have h := vUnique.length_le_of_subset vRange
    rw [slotSize] at h
    have h3 := (pathSizes (weights xs) 3).2.2
    rw [Cube.triples] at h3
    omega
  have cv : 2*((weights xs).missed : Int) ≤ ordered (models ts) := by
    have h := (noDup _ (distinct blank (weights xs).present.up 5) 2).length_le_of_subset cover
    rw [slotSize] at h
    have h5 := (pathSizes (weights xs).present.up 5).1
    unfold Cube.missed
    omega

  have high := sharpen xs unique _ fits size cv (triangleCap xs ts tUnique localData)
    (capacity k lo xs ts f hu tw charts)
  have low := HullLoss827.weightedBound k lo hi fs v part
  rw [hits,loss,← Int.mul_assoc,Int.mul_comm _ 2] at low
  have h := List.all_eq_true.mp HullLoss827.ranges (k-23) (List.mem_range.mpr (by omega))
  simp only [show 23+(k-23)=k by omega,decide_eq_true_eq] at h
  exact HullLoss827.combine _ _ _ _ _ _ (by omega) (by omega) low high

theorem convexValue : HullLoss827.floorBound 37 = 5755 := by decide
#print axioms fromFans
#print axioms convexValue
end TripleCharge
namespace Sites827
open HullLoss827 Plane827 Lean.Grind
noncomputable section
open Classical
set_option maxHeartbeats 2000000
abbrev V := Fin 37
def all := List.finRange 37
def ns (a : V) := all.erase a

theorem mem (a b : V) : b ∈ ns a ↔ b ≠ a := by
  simp [ns,all,(List.nodup_finRange 37).mem_erase_iff]
theorem nd (a : V) : (ns a).Nodup := (List.nodup_finRange 37).erase _
theorem len (a : V) : (ns a).length=36 := by
  unfold ns all
  rw [List.length_erase_of_mem (List.mem_finRange a),List.length_finRange]

variable {K : Type} [Field K] [IsCharP K 0]
structure Config (K : Type) [Field K] where
  pt : V → Pt K
  inj : ∀ {i j}, pt i = pt j → i=j
  sep : ∀ i j, i ≠ j → d (pt i) (pt j) ≠ 0
  general : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → noncol (pt i) (pt j) (pt k)
  four : NoFour (fun p => ∃ i, pt i = p)

namespace Config
variable (X : Config K)
def tri (a b c : V) (r : K) :=
  edge (fun p => ∃ i, X.pt i = p) (X.pt a) (X.pt b) (X.pt c) r
def good (a b c : V) := a ≠ b ∧ a ≠ c ∧ b ≠ c
theorem existence (a b c : V) (h : good a b c) : ∃ r, X.tri a b c r := by
  obtain ⟨o,r,ho⟩ := circle (X.general a b c h.1 h.2.1 h.2.2)
  exact ⟨r,⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩,fun e => h.1 (X.inj e),
    fun e => h.2.1 (X.inj e),fun e => h.2.2 (X.inj e),o,ho⟩
def rad (a b c : V) : K := if h : good a b c then (X.existence a b c h).choose else 0
theorem spec (a b c : V) (r : K) : X.tri a b c r ↔ good a b c ∧ X.rad a b c = r := by
  by_cases h : good a b c
  · have u := (X.existence a b c h).choose_spec
    rw [rad,dif_pos h]
    constructor
    · intro v
      obtain ⟨_,_,_,_,_,_,o,ho⟩ := u
      obtain ⟨_,_,_,_,_,_,p,hp⟩ := v
      exact ⟨h,(unique (X.general a b c h.1 h.2.1 h.2.2) ho hp).2⟩
    · rintro ⟨_,rfl⟩; exact u
  · unfold tri edge good at *
    grind

def E (a : V) (r : K) (b c : V) : Int := if X.tri a b c r then 1 else 0
omit [IsCharP K 0] in
theorem symm (a b c : V) (r : K) : X.E a r b c = X.E a r c b := by
  have h : X.tri a b c r ↔ X.tri a c b r := ⟨swapEdge,swapEdge⟩
  simp only [E,h]
theorem loop (a b : V) (r : K) : X.E a r b b = 0 := by
  simp [E,X.spec,good]
def degree (a : V) (r : K) (b : V) := tot (ns a) (X.E a r b)

theorem atMostTwo (a b c e f : V) (r : K) (u : X.tri a b c r)
    (v : X.tri a b e r) (w : X.tri a b f r) : c=e ∨ c=f ∨ e=f := by
  have h := X.sep a b ((X.spec a b c r).mp u).1.1
  rcases degreeTwo X.four h u v w with p|p|p
  · exact Or.inl (X.inj p)
  · exact Or.inr (Or.inl (X.inj p))
  · exact Or.inr (Or.inr (X.inj p))
end Config

variable {α β : Type}
def distinct [DecidableEq α] : List α → List α
  | [] => []
  | x::xs => if x ∈ distinct xs then distinct xs else x::distinct xs
theorem distinctSpec [DecidableEq α] (xs : List α) :
    (distinct xs).Nodup ∧ ∀ x, x ∈ distinct xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [distinct]
  | cons a xs ih =>
    rw [distinct]
    split <;> simp only [List.nodup_cons,List.mem_cons] <;> grind

def testP (P : α → Prop) : α → Bool := fun x => decide (P x)
def num (xs : List α) (P : α → Prop) : Int := ((xs.filter (fun x => decide (P x))).length:Int)
theorem numTot (xs : List α) (P : α → Prop) :
    num xs P = tot xs (fun x => if P x then 1 else 0) := by
  induction xs with
  | nil => simp [num,tot]
  | cons a xs ih =>
    by_cases h : P a <;> simp [num,tot,h] at * <;> omega
theorem single (xs : List α) (u : xs.Nodup) (x : α) (m : x ∈ xs) :
    tot xs (fun y => if x=y then 1 else 0) = 1 := by
  induction xs with
  | nil => simp at m
  | cons a xs ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp u
    rcases List.mem_cons.mp m with h|h
    · subst a
      have z : xs.filter (fun y => decide (x=y)) = [] := by
        apply List.filter_eq_nil_iff.mpr; intro y hy; simp; grind
      have zz := numTot xs (fun y => x=y)
      unfold num at zz
      rw [z] at zz
      simp only [tot,List.map_cons,List.sum_cons] at *
      simp [← zz]
    · have ne : x ≠ a := by grind
      specialize ih d h
      simpa [tot,ne] using ih
theorem bin (xs : List α) (f : α → Int) (h : ∀ x ∈ xs, f x = 0 ∨ f x = 1 ∨ f x = 2) :
    tot xs f = num xs (fun x => f x = 1) + 2*num xs (fun x => f x = 2) ∧
    num xs (fun x => f x ≠ 1) = num xs (fun x => f x = 2)+num xs (fun x => f x = 0) ∧
    num xs (fun x => f x = 1)+num xs (fun x => f x ≠ 1) = xs.length := by
  simp only [numTot]
  induction xs with
  | nil => simp [tot]
  | cons a xs ih =>
    specialize ih (fun x hx => h x (by simp [hx]))
    rcases h a (by simp) with e|e|e <;> simp [tot,e] at * <;> omega

namespace Config
variable (X : Config K)
def palette := distinct (all.flatMap (fun a => all.flatMap (fun b => all.map (X.rad a b))))
theorem paletteSpec (a b c : V) : X.palette.Nodup ∧ X.rad a b c ∈ X.palette := by
  unfold palette
  exact ⟨(distinctSpec _).1,(distinctSpec _).2 _ |>.mpr
    (List.mem_flatMap.mpr ⟨a,List.mem_finRange _,List.mem_flatMap.mpr
      ⟨b,List.mem_finRange _,List.mem_map.mpr ⟨c,List.mem_finRange _,rfl⟩⟩⟩)⟩

theorem cap (a b : V) (r : K) :
    X.degree a r b = 0 ∨ X.degree a r b = 1 ∨ X.degree a r b = 2 := by
  unfold degree E
  rw [← numTot]
  let xs := (ns a).filter (fun c => decide (X.tri a b c r))
  have nod : xs.Nodup := (nd a).sublist (List.filter_sublist)
  have incl : ∀ c ∈ xs, X.tri a b c r := by
    intro c hc; exact of_decide_eq_true (List.mem_filter.mp hc).2
  suffices xs.length ≤ 2 by
    change (xs.length:Int) = 0 ∨ (xs.length:Int) = 1 ∨ (xs.length:Int) = 2
    omega
  generalize xs = ys at nod incl ⊢
  match ys with
  | [] | [_] | [_,_] => simp
  | c::e::f::zs =>
    have h := X.atMostTwo a b c e f r (incl c (by simp)) (incl e (by simp)) (incl f (by simp))
    simp only [List.nodup_cons,List.mem_cons] at nod
    grind

theorem all35 (a b : V) (h : b ≠ a) :
    tot X.palette (fun r => X.degree a r b) = 35 := by
  unfold degree
  rw [exchange X.palette (ns a) (fun r c => X.E a r b c)]
  have eq := Fan.equalSum (ns a) (fun c => tot X.palette (fun r => X.E a r b c))
    (fun c => if b=c then 0 else 1) (by
      intro c hc
      by_cases z : b=c
      · subst c
        have aux (rs : List K) : tot rs (fun r => X.E a r b b) = 0 := by
          induction rs <;> simp_all only [tot,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,loop,Int.zero_add]
        simp [aux]
      · have g : good a b c := ⟨Ne.symm h,Ne.symm ((mem _ _).mp hc),z⟩
        obtain ⟨n,m⟩ := X.paletteSpec a b c
        simp only [E,X.spec,g,true_and,if_neg z]
        exact single _ n _ m)
  rw [eq]
  have s := single _ (nd a) b ((mem _ _).mpr h)
  have aux (xs : List V) : tot xs (fun c => if b=c then 0 else 1) +
      tot xs (fun c => if b=c then 1 else 0) = xs.length := by
    induction xs <;> simp_all only [tot,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,
      List.length_nil,List.length_cons,Int.natCast_add,Int.natCast_one] <;> grind
  have := aux (ns a)
  have g : tot (ns a) (fun c => if b=c then 1 else 0) = 1 := by
    exact Eq.trans (Fan.equalSum _ _ _ (by intros; split <;> simp_all)) s
  rw [g,len] at this
  exact (show ∀ x : Int, x + 1 = 36 → x = 35 from by intros; omega) _ this

def mult (a b : V) := num X.palette (fun r => X.degree a r b = 2)
theorem singles (a b : V) (h : b ≠ a) :
    num X.palette (fun r => X.degree a r b = 1) + 2*X.mult a b = 35 := by
  rw [← X.all35 a b h]
  exact (bin _ _ (fun r _ => X.cap a b r)).1.symm

def m (a : V) (r : K) := tot (ns a) fun i =>
  tot (ns a) fun j => if i<j then X.E a r i j else 0
def q (a : V) (r : K) := num (ns a) (fun b => X.degree a r b = 2)
def holes (a : V) (r : K) := num (ns a) (fun b => X.degree a r b = 0)
def mixed (a : V) (r : K) := tot (ns a) fun i =>
  tot (ns a) fun j => if X.degree a r i = 1 ∧ X.degree a r j = 2 then X.E a r i j else 0
def g (a : V) (r : K) := 36*X.m a r+36*X.q a r-2*X.m a r*X.m a r-X.mixed a r

theorem handshake (a : V) (r : K) : 2*X.m a r = tot (ns a) (X.degree a r) := by
  let f := fun i j => if i<j then X.E a r i j else 0
  have flip := exchange (ns a) (ns a) f
  have row (i : V) : X.degree a r i = tot (ns a) (f i) + tot (ns a) (fun j => f j i) := by
    have e := Fan.equalSum (ns a) (X.E a r i) (fun j => 1*f i j+1*f j i) (by
      intro j _
      unfold f
      have hh := X.symm a i j r
      by_cases h : i=j
      · subst j; simp [X.loop]
      · rcases Nat.lt_or_gt_of_ne (show i.val ≠ j.val from fun he => h (Fin.ext he)) with p|p
        · have u : i < j := p
          have v : ¬ j < i := Fin.not_lt.mpr (Fin.le_of_lt u)
          simp [u,v]
        · have u : j < i := p
          have v : ¬ i < j := Fin.not_lt.mpr (Fin.le_of_lt u)
          simp [u,v,hh])
    rw [linearSum _ (f i) (fun j => f j i),Int.one_mul,Int.one_mul] at e
    exact e
  have u := Fan.equalSum (ns a) (X.degree a r)
    (fun i => 1*tot (ns a) (f i)+1*tot (ns a) (fun j => f j i))
    (fun i _ => by simp only [Int.one_mul,row])
  rw [u,linearSum _ (fun i => tot (ns a) (f i)) (fun i => tot (ns a) (fun j => f j i)),← flip]
  change 2*X.m a r = 1*X.m a r + 1*X.m a r
  omega

omit [IsCharP K 0] in
theorem mixedCap (a : V) (r : K) :
    X.mixed a r ≤ num (ns a) (fun i => X.degree a r i = 1) ∧
    X.mixed a r ≤ 2*X.q a r := by
  let f := fun i j => if X.degree a r i = 1 ∧ X.degree a r j = 2 then X.E a r i j else 0
  have pos (i j : V) : 0 ≤ X.E a r i j := by unfold E; split <;> decide
  unfold mixed q
  rw [numTot,numTot,← scale]
  constructor
  · apply mono; intro i _
    by_cases h : X.degree a r i = 1
    · rw [if_pos h,← h]
      apply mono; intro j _
      split <;> first | exact Int.le_refl _ | exact pos _ _
    · rw [if_neg h]
      have z (xs : List V) : tot xs (f i) = 0 := by
        induction xs <;> simp_all [tot,f]
      exact Int.le_of_eq (z _)
  · rw [exchange _ _ f]
    apply mono; intro j _
    by_cases h : X.degree a r j = 2
    · rw [if_pos h,Int.mul_one,← h]
      apply mono; intro i _
      unfold f
      rw [X.symm a i j r]
      split <;> first | exact Int.le_refl _ | exact pos _ _
    · rw [if_neg h,Int.mul_zero]
      have z (xs : List V) : tot xs (fun i => f i j) = 0 := by
        induction xs <;> simp_all [tot,f]
      exact Int.le_of_eq (z _)

def fan (a : V) (w : V → Int) : Fan V K :=
  ⟨ns a,X.palette,w,X.mult a,X.m a,X.q a,X.holes a,X.g a,X.mixed a,
   fun r i => (X.degree a r i).toNat⟩

theorem valid (a : V) (w : V → Int) (p : Nat)
    (ord : (ns a).map w = slots p ∨ ∀ i ∈ ns a, w i = 0) : (X.fan a w).Valid p := by
  have B (r : K) := bin (ns a) (X.degree a r) (fun i _ => X.cap a i r)
  constructor
  · exact ord
  · intro i hi
    have e : (fun r => (X.degree a r i).toNat == 1) = (testP (fun r => X.degree a r i = 1)) := by
      funext r
      rcases X.cap a i r with h|h|h <;> simp [testP,h]
    unfold fan; dsimp only; rw [e]
    exact X.singles a i ((mem a i).mp hi)
  · intro r _
    have e : (X.fan a w).active r = (testP (fun i => X.degree a r i ≠ 1)) := by
      funext i
      rcases X.cap a i r with h|h|h <;> simp [Fan.active,fan,testP,h]
    rw [e]
    exact (B r).2.1
  · intro r _
    obtain ⟨s,t,u⟩ := B r
    rw [len] at u
    obtain ⟨l,h⟩ := X.mixedCap a r
    have hand := X.handshake a r
    simp only [fan,g,q,holes,num] at *
    omega

end Config

theorem assign (xs : List V) (ys : List Int) (ndx : xs.Nodup) (sz : xs.length = ys.length) :
    ∃ w : V → Int, xs.map w = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at sz
    | cons y ys =>
      obtain ⟨n,d⟩ := List.nodup_cons.mp ndx
      obtain ⟨w,hw⟩ := ih ys d (by simpa using sz)
      refine ⟨fun i => if i=x then y else w i,?_⟩
      simp only [List.map_cons,if_true,List.cons.injEq,true_and]
      rw [← hw]
      apply List.map_congr_left
      intro i hi
      have h : i ≠ x := by grind
      simp [h]

namespace Config
variable (X : Config K)
theorem construct (a : V) (p : Nat) (hc : check p = true) :
    ∃ w : V → Int, (ns a).map w = slots p ∧ (X.fan a w).Valid p ∧
      (X.fan a w).weighted ≤ p*(X.fan a w).loss := by
  have eq : (ns a).length = (slots p).length := by
    simp only [check,Bool.and_eq_true,beq_iff_eq] at hc
    exact (len a).trans hc.1.1.1.1.symm
  obtain ⟨w,hw⟩ := assign _ _ (nd a) eq
  have v := X.valid a w p (.inl hw)
  exact ⟨w,hw,v,(X.fan a w).aggregate hc v⟩
#print axioms construct

/-- The palette includes zero as a harmless empty class for degenerate indices. -/
def contained (ys : List V) (a b c : V) := a ∈ ys ∧ b ∈ ys ∧ c ∈ ys
def different (a b c d e f : V) : Prop := ¬ (a ∈ [d,e,f] ∧ b ∈ [d,e,f] ∧ c ∈ [d,e,f])
def witness (ys : List V) := ∃ a b c d e f r,
  contained ys a b c ∧ contained ys d e f ∧ different a b c d e f ∧
  X.tri a b c r ∧ X.tri d e f r
def bad (ys : List V) := ∃ a b c e r, contained ys a b c ∧ e ∈ ys ∧
  c ≠ e ∧ X.tri a b c r ∧ X.tri a b e r

/-- Two distinct line vertices with no common endpoint or common line neighbor. -/
def free (ys : List V) (a b c d e : V) (r : K) :=
  [a,b,c,d,e].Nodup ∧ (∀ i, i ∈ ys ↔ i ∈ [a,b,c,d,e]) ∧
  X.tri a b c r ∧ X.tri a d e r ∧
  ∀ i j, i ∈ [b,c] → j ∈ [d,e] → ¬ X.tri a i j r

omit [IsCharP K 0] in
theorem rotate {a b c : V} {r : K} (h : X.tri a b c r) : X.tri b c a r := by
  obtain ⟨xa,xb,xc,i,j,k,o,v⟩ := h
  exact ⟨xb,xc,xa,k,Ne.symm i,Ne.symm j,o,v.2.1,v.2.2,v.1⟩

omit [IsCharP K 0] in
theorem reroot {a b c t : V} {r : K} (h : X.tri a b c r) (ht : t ∈ [a,b,c]) :
    ∃ i j, X.tri t i j r ∧ ∀ x, x ∈ [t,i,j] ↔ x ∈ [a,b,c] := by
  simp at ht
  rcases ht with rfl|rfl|rfl
  · exact ⟨b,c,h,fun _ => Iff.rfl⟩
  · exact ⟨c,a,X.rotate h,by simp; grind⟩
  · exact ⟨a,b,X.rotate (X.rotate h),by simp; grind⟩

theorem common {ys : List V} (sz : ys.length = 5)
    {a b c d e f : V} (u : contained ys a b c) (v : contained ys d e f)
    (g : good a b c) (h : good d e f) :
    ∃ t, t ∈ [a,b,c] ∧ t ∈ [d,e,f] := by
  apply Classical.byContradiction
  intro n
  have nd6 : [a,b,c,d,e,f].Nodup := by
    have z (x : V) (hx : x ∈ [a,b,c]) : x ∉ [d,e,f] := fun q => n ⟨x,hx,q⟩
    have A := z a (by simp)
    have B := z b (by simp)
    have C := z c (by simp)
    simp [good,List.nodup_cons] at A B C g h ⊢
    grind
  have sub : [a,b,c,d,e,f] ⊆ ys := by
    intro x hx; simp at hx; unfold contained at *; grind
  have := nd6.length_le_of_subset sub
  simp [sz] at this

theorem clean {ys : List V} (sz : ys.length = 5) (no : ¬ X.bad ys)
    {a b c d e : V} {r : K}
    (h : X.tri a b c r) (g : X.tri a d e r)
    (inc : [a,b,c,d,e] ⊆ ys)
    (diff : different a b c a d e) :
    X.free ys a b c d e r := by
  have distinct := ((X.spec a b c r).mp h).1
  have other := ((X.spec a d e r).mp g).1
  have clash {i j k : V} (hi : i ∈ [a,b,c,d,e]) (hj : j ∈ [a,b,c,d,e])
      (hk : k ∈ [a,b,c,d,e]) (p : X.tri a i j r) (q : X.tri a i k r) : j = k := by
    apply Classical.byContradiction; intro ne
    exact no ⟨a,i,j,k,r,⟨inc (by simp),inc hi,inc hj⟩,inc hk,ne,p,q⟩
  have A : b ≠ d := by
    intro eq; subst d
    have := clash (by simp) (by simp) (by simp) h g
    simp [different,this] at diff
  have B : b ≠ e := by
    intro eq; subst e
    have := clash (i:=b) (j:=c) (k:=d) (by simp) (by simp) (by simp) h (swapEdge g)
    simp [different,this] at diff
  have C : c ≠ d := by
    intro eq; subst d
    have := clash (i:=c) (j:=b) (k:=e) (by simp) (by simp) (by simp) (swapEdge h) g
    simp [different,this] at diff
  have D : c ≠ e := by
    intro eq; subst e
    have := clash (i:=c) (j:=b) (k:=d) (by simp) (by simp) (by simp) (swapEdge h) (swapEdge g)
    simp [different,this] at diff
  have nd5 : [a,b,c,d,e].Nodup := by
    simp [good,List.nodup_cons] at distinct other ⊢; grind
  refine ⟨nd5,?_,h,g,?_⟩
  · intro x
    refine ⟨fun hx => ?_,fun hx => inc hx⟩
    apply Classical.byContradiction
    intro nx
    have nd6 := List.nodup_cons.mpr ⟨nx,nd5⟩
    have sub : x::[a,b,c,d,e] ⊆ ys := by
      intro y hy; rcases List.mem_cons.mp hy with rfl|m
      · exact hx
      · exact inc m
    have := nd6.length_le_of_subset sub
    simp [sz] at this
  · intro i j hi hj cross
    have hj' : j ∈ [a,b,c,d,e] := by simp at hj ⊢; grind
    simp at hi hj
    rcases hi with rfl|rfl
    · have := clash (by simp) (by simp) hj' h cross
      grind
    · have := clash (i:=i) (j:=b) (k:=j) (by simp) (by simp) hj' (swapEdge h) cross
      grind

omit [IsCharP K 0] in
theorem reverse {ys : List V} {a b c d e : V} {r : K} (h : X.free ys a b c d e r) :
    X.free ys a d e b c r := by
  obtain ⟨nd,w,u,v,no⟩ := h
  refine ⟨?_,?_,v,u,?_⟩
  · simp [List.nodup_cons] at nd ⊢; grind
  · intro x; rw [w]; simp; grind
  · intro i j hi hj p; exact no j i hj hi (swapEdge p)

theorem coverage {ys : List V} (sz : ys.length = 5)
    (collision : X.witness ys) (no : ¬ X.bad ys) :
    ∃ a b c d e r, X.free ys a b c d e r ∧ X.free ys a d e b c r := by
  obtain ⟨a,b,c,d,e,f,r,u,v,diff,h,g⟩ := collision
  obtain ⟨t,ht,ht'⟩ := common sz u v ((X.spec a b c r).mp h).1 ((X.spec d e f r).mp g).1
  obtain ⟨i,j,p,pi⟩ := X.reroot h ht
  obtain ⟨k,l,q,qi⟩ := X.reroot g ht'
  have sub : [t,i,j,k,l] ⊆ ys := by
    have left : [a,b,c] ⊆ ys := by intro x hx; simp at hx; unfold contained at u; grind
    have right : [d,e,f] ⊆ ys := by intro x hx; simp at hx; unfold contained at v; grind
    intro x hx
    by_cases w : x ∈ [t,i,j]
    · exact left ((pi x).mp w)
    exact right ((qi x).mp (by simp at w hx ⊢; grind))
  have distinct : different t i j t k l := by
    intro bad
    have includeAll (x : V) (m : x ∈ [a,b,c]) : x ∈ [d,e,f] := by
      apply (qi x).mp
      have z := (pi x).mpr m
      simp at z; grind
    exact diff ⟨includeAll a (by simp),includeAll b (by simp),includeAll c (by simp)⟩
  have res := X.clean sz no p q sub distinct
  exact ⟨t,i,j,k,l,r,res,X.reverse res⟩
#print axioms coverage
end Config
open LinkSlots Collision37 Shadow37
def read : List V → Path → List V
  | i::is,b::bs => if b then i::read is bs else read is bs
  | _,_ => []
theorem sub (is : List V) (p : Path) : (read is p).Sublist is := by
  induction is generalizing p with
  | nil => simp [read]
  | cons i is ih =>
    cases p with
    | nil => simp [read]
    | cons b bs =>
      cases b
      · exact (ih bs).cons i
      · exact (ih bs).cons_cons i

def value {n : Nat} : Cube n → Path → Int
  | .leaf x,_ => x
  | .fork a _,false::p => value a p
  | .fork  _ b,true::p => value b p
  | .fork _ _,[] => 0
theorem decode {n : Nat} (x : Cube n) (p : Path) (k : Int)
    (is : List V) (l : is.length = n) (h : p ∈ paths blank x k) :
    (read is p).length = k ∧ value x p = 0 ∧ p.length = n := by
  induction n generalizing p k is with
  | zero =>
    cases x with
    | leaf v =>
      simp [paths,blank] at h
      simp [h.1.1,h.1.2,h.2,List.length_eq_zero_iff.mp l,read,value]
  | succ n ih =>
    cases is with
    | nil => simp at l
    | cons i is =>
      simp at l
      cases x with
      | fork a b =>
        rw [paths,List.mem_append] at h
        rcases h with ha|hb
        · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
          obtain ⟨u,v,w⟩ := ih a q k is l hq
          simp [read,value,u,v,w]
        · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
          obtain ⟨u,v,w⟩ := ih b q (k-1) is l hq
          simp [read,value,u,v,w]

theorem plus {n : Nat} (a b : Cube n) (p : Path) :
    value (a.add b) p = value a p + value b p := by
  induction n generalizing p with
  | zero => cases a; cases b; rfl
  | succ n ih =>
    cases a; cases b; cases p with
    | nil => simp [value,Cube.add]
    | cons c p => cases c <;> simp [Cube.add,value,ih]

theorem positive {n : Nat} (x : Cube n) (p : Path) :
    0 ≤ value x.present p ∧ 0 ≤ value x.present.up p := by
  induction n generalizing p with
  | zero => cases x; simp [Cube.present,Cube.up,value]; split <;> decide
  | succ n ih =>
    cases x with
    | fork a b =>
      cases p with
      | nil => simp [Cube.present,Cube.up,value]
      | cons c p =>
        have u := ih a p
        have v := ih b p
        cases c <;> simp [Cube.present,Cube.up,value,plus] <;> omega

theorem hit {n : Nat} (xs : List (Ticket n)) (t : Ticket n) (m : t ∈ xs) :
    value (Ticket.hist n xs).present (trace t) = 1 := by
  induction n with
  | zero =>
    have ne : xs ≠ [] := by intro e; simp [e] at m
    cases t; simp [value,Ticket.hist,Cube.present,ne]
  | succ n ih =>
    cases t with
    | bit b t =>
      have h := ih _ t ((Ticket.memSide b xs t).mpr m)
      cases b <;> exact h

/-- Add exactly one site to the four bits of a collision record. -/
inductive Extend : Path → Path → Prop where
  | first (p : Path) : Extend (false::p) (true::p)
  | later (b : Bool) {p q : Path} : Extend p q → Extend (b::p) (b::q)

theorem covered {n : Nat} (xs : List (Ticket n)) (t : Ticket n) (m : t ∈ xs)
    (p : Path) (h : Extend (trace t) p) : 0 < value (Ticket.hist n xs).present.up p := by
  induction n generalizing p with
  | zero => cases t; simp only [trace] at h; cases h
  | succ n ih =>
    cases t with
    | bit b t =>
      have ht := (Ticket.memSide b xs t).mpr m
      simp only [trace] at h
      cases h with
      | first =>
        have v := hit _ t ht
        have z := (positive (Ticket.hist n (Ticket.side true xs)) (trace t)).2
        simp only [Ticket.hist,Cube.present,Cube.up,value,plus]
        omega
      | later b e =>
        have v := ih _ t ht _ e
        cases b
        · exact v
        · simp only [Ticket.hist,Cube.present,Cube.up,value,plus]
          exact Int.add_pos_of_nonneg_of_pos (positive _ _).1 v

theorem inclBits (is : List V) (p q : Path) (nod : is.Nodup)
    (lp : p.length = is.length) (lq : q.length = is.length)
    (u : read is p ⊆ read is q) :
    ((read is p).length = (read is q).length → p=q) ∧
    ((read is p).length + 1 = (read is q).length → Extend p q) := by
  induction is generalizing p q with
  | nil => simp at lp lq; simp [lp,lq,read]
  | cons i is ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp nod
    have lack (xs : Path) : i ∉ read is xs := fun h => n ((sub _ _).subset h)
    cases p with
    | nil => simp at lp
    | cons b p =>
      cases q with
      | nil => simp at lq
      | cons c q =>
        simp only [List.length_cons,Nat.succ.injEq] at lp lq
        have small : read is p ⊆ read is q := by
          intro v hv
          have ne : v ≠ i := by intro e; subst v; exact lack p hv
          have hm : v ∈ read (i::is) (b::p) := by cases b <;> simp [read,hv]
          have um := u hm
          cases c <;> simpa [read,ne] using um
        obtain ⟨eq,ext⟩ := ih p q d lp lq small
        have le := ((sub is p).nodup d).length_le_of_subset small
        cases b <;> cases c
        · exact ⟨fun h => congrArg (false::·) (eq h),fun h => .later false (ext h)⟩
        · simp only [read,Bool.false_eq_true,if_false,if_true,List.length_cons]
          constructor
          · omega
          · intro h; rw [eq (by omega)]; exact .first _
        · exact False.elim (lack q (u (List.mem_cons_self)))
        · simp only [read,if_true,List.length_cons]
          exact ⟨fun h => congrArg (true::·) (eq (by omega)),fun h => .later true (ext (by omega))⟩

theorem traceSize {n : Nat} (t : Ticket n) (is : List V) (l : is.length = n) :
    (trace t).length=n ∧ ((read is (trace t)).length:Int)=t.rank := by
  induction n generalizing is with
  | zero => cases t; simp [trace,Ticket.rank,List.length_eq_zero_iff.mp l,read]
  | succ n ih =>
    cases t with
    | bit b t =>
      cases is with
      | nil => simp at l
      | cons i is =>
        simp at l
        obtain ⟨u,v⟩ := ih t is l
        cases b <;> simp [trace,Ticket.rank,read,u,v]

theorem blankClean (xs : List Marked) (p : Path)
    (h : p ∈ paths blank (weights xs).present.up 5) (t : Ticket 37)
    (ht : t ∈ records xs) : ¬ read all (trace t) ⊆ read all p := by
  intro u
  have n : all.length=37 := List.length_finRange
  obtain ⟨five,z,l⟩ := decode _ p 5 all n h
  obtain ⟨sz,rk⟩ := traceSize t all n
  have rank : t.rank=4 := by
    obtain ⟨a,_,m⟩ := List.mem_flatMap.mp ht
    exact a.rankFour t m
  have ex := (inclBits all (trace t) p (List.nodup_finRange _) (sz.trans n.symm)
    (l.trans n.symm) u).2 (by omega)
  have po := covered _ t ht p ex
  unfold Collision37.weights at z
  omega

namespace Config
variable (X : Config K)
def touch (a b c d : V) := a=c ∨ a=d ∨ b=c ∨ b=d

/-- Each collision has a ticket on its actual four sites. -/
def Records (xs : List Marked) :=
  ∀ a b c e r, c ≠ e → X.tri a b c r → X.tri a b e r →
    ∃ t ∈ records xs, read all (trace t) ⊆ [a,b,c,e]

/-- Every pair of disjoint link edges is represented before testing
for a common neighbor. Opposite orderings receive different slots. -/
def Realizes (ts : List Tagged) :=
  ∀ p : Path, p.length=37 → ∀ a b c d e r, [a,b,c,d,e].Nodup →
    (∀ x, x ∈ read all p ↔ x ∈ [a,b,c,d,e]) →
    X.tri a b c r → X.tri a d e r →
    ∃ t ∈ ts, ∃ (i j : Fin t.1.p.m) (L R : Fin t.1.p.m → V),
      L i=b ∧ R i=c ∧ L j=d ∧ R j=e ∧
      (∀ k, X.tri a (L k) (R k) r) ∧
      (∀ k l, t.1.graph.a k l=1 → touch (L k) (R k) (L l) (R l)) ∧
      (t.2.pair i j).1=p ∧ (t.2.pair j i).1=p ∧ (t.2.pair i j).2 ≠ (t.2.pair j i).2

omit [IsCharP K 0] in
theorem noBridge {a b c d e u v : V} {r : K} (nd5 : [a,b,c,d,e].Nodup)
    (no : ∀ i j, i ∈ [b,c] → j ∈ [d,e] → ¬ X.tri a i j r)
    (g : X.tri a u v r) (s : touch b c u v) (t : touch d e u v) : False := by
  have orients : (u ∈ [b,c] ∧ v ∈ [d,e]) ∨ (v ∈ [b,c] ∧ u ∈ [d,e]) := by
    simp [touch,List.nodup_cons] at nd5 s t ⊢
    grind
  rcases orients with h|h
  · exact no u v h.1 h.2 g
  · exact no v u h.1 h.2 (swapEdge g)

omit [IsCharP K 0] in
theorem lineFree {a b c d e : V} {r : K} {ys : List V} (h : X.free ys a b c d e r)
    (t : Tagged) (i j : Fin t.1.p.m) (L R : Fin t.1.p.m → V)
    (ib : L i=b) (ic : R i=c) (jd : L j=d) (je : R j=e)
    (actual : ∀ k, X.tri a (L k) (R k) r)
    (adj : ∀ k l, t.1.graph.a k l=1 → touch (L k) (R k) (L l) (R l)) :
    t.1.graph.free i j = 1 := by
  obtain ⟨n,_,_,_,no⟩ := h
  have sep : ¬touch b c d e := by simp [touch,List.nodup_cons] at n ⊢; grind
  have ne : i ≠ j := by intro eq; subst j; unfold touch at sep; grind
  have z : t.1.graph.a i j = 0 := by
    rcases t.1.graph.binary i j with u|u
    · exact u
    · exact False.elim (sep (by simpa only [ib,ic,jd,je] using adj i j u))
  have cm : t.1.graph.common i j = 0 := by
    have zero (k : Fin t.1.p.m) : t.1.graph.a i k*t.1.graph.a j k=0 := by
      rcases t.1.graph.binary i k with x|x
      · simp [x]
      rcases t.1.graph.binary j k with y|y
      · simp [y]
      exact False.elim (X.noBridge n no (actual k)
        (by simpa only [ib,ic] using adj i k x) (by simpa only [jd,je] using adj j k y))
    unfold LinkBound.Line.common LinkBound.s
    induction List.finRange t.1.p.m with
    | nil => rfl
    | cons k ks ih => rw [List.map_cons,List.sum_cons,ih,zero,Int.zero_add]
  simp [LinkBound.Line.free,ne,z,cm]

theorem cover (xs : List Marked) (ts : List Tagged)
    (counter : ∀ ys : List V, ys.Nodup → ys.length = 5 → X.witness ys)
    (recOK : X.Records xs) (modelsOK : X.Realizes ts) :
    LinkSlots.slots (paths blank (Collision37.weights xs).present.up 5) 2 ⊆ allP ts := by
  intro z hz
  obtain ⟨p,hp,m⟩ := List.mem_flatMap.mp hz
  obtain ⟨slot,_,rfl⟩ := List.mem_map.mp m
  obtain ⟨five,_,lenp⟩ := decode _ p 5 all List.length_finRange hp
  have sz : (read all p).length = 5 := by omega
  have no : ¬ X.bad (read all p) := by
    rintro ⟨a,b,c,e,r,abc,he,ne,u,v⟩
    obtain ⟨t,mt,subt⟩ := recOK a b c e r ne u v
    apply blankClean xs p hp t mt
    intro x hx
    have h := subt hx
    simp at h; unfold contained at abc; grind
  have cnt := counter _ ((sub all p).nodup (List.nodup_finRange _)) sz
  obtain ⟨a,b,c,d,e,r,h,h'⟩ := X.coverage sz cnt no
  obtain ⟨t,ht,i,j,L,R,ib,ic,jd,je,actual,adj,fst,snd,diff⟩ :=
    modelsOK p lenp a b c d e r h.1 h.2.1 h.2.2.1 h.2.2.2.1
  have on (u v : Fin t.1.p.m) (ok : t.1.graph.free u v=1) :
      t.2.pair u v ∈ allP ts := by
    exact List.mem_flatMap.mpr ⟨t,ht,List.mem_flatMap.mpr ⟨u,List.mem_finRange _,
      List.mem_flatMap.mpr ⟨v,List.mem_finRange _,by simp [ok]⟩⟩⟩
  have ch : slot=(t.2.pair i j).2 ∨ slot=(t.2.pair j i).2 := by omega
  rcases ch with eq|eq
  · rw [eq,←fst]; exact on i j (X.lineFree h t i j L R ib ic jd je actual adj)
  · rw [eq,←snd]; exact on j i (X.lineFree h' t j i L R jd je ib ic actual adj)
#print axioms cover

end Config
structure Order where
  neighbors : V → List V
  perm : ∀ a, (neighbors a).Perm (ns a)
  hull : V → Bool

def Order.weight (O : Order) (p : Nat) (a : V) : V → Int :=
  if O.hull a then
    if h : (O.neighbors a).length = (slots p).length then
      (assign _ _ ((O.perm a).nodup_iff.mpr (nd a)) h).choose
    else fun _ => 0
  else fun _ => 0

namespace Config
variable (X : Config K)
def orderedFan (O : Order) (p : Nat) (a : V) :=
  {X.fan a (O.weight p a) with sites := O.neighbors a}
def fans (O : Order) (p : Nat) := all.map (X.orderedFan O p)

theorem fanValid (O : Order) (p : Nat) (hc : check p = true)
    (a : V) : (X.orderedFan O p a).Valid p := by
  have v := X.valid a (fun _ => 0) p (Or.inr (by simp))
  constructor
  · change (O.neighbors a).map (O.weight p a) = slots p ∨
      ∀ i ∈ O.neighbors a, O.weight p a i = 0
    by_cases h : O.hull a = true
    · have eq : (O.neighbors a).length = (slots p).length := by
        simp only [check,Bool.and_eq_true,beq_iff_eq] at hc
        exact (O.perm a).length_eq.trans ((len a).trans hc.1.1.1.1.symm)
      left
      rw [Order.weight,if_pos h,dif_pos eq]
      exact (assign _ _ ((O.perm a).nodup_iff.mpr (nd a)) eq).choose_spec
    · right; simp [Order.weight,h]
  · intro i hi
    have u := v.singles i ((O.perm a).mem_iff.mp hi)
    simp only [orderedFan,fan] at u ⊢; exact u
  · intro r hr
    have eq := ((O.perm a).filter ((X.orderedFan O p a).active r)).length_eq
    have u := v.counts r
    simp only [orderedFan,fan] at u hr
    specialize u hr
    simp only [orderedFan,fan] at u eq ⊢
    rw [eq]; exact u
  · have u := v.row
    simp only [orderedFan,fan] at u ⊢; exact u

theorem validAll (O : Order) (p : Nat) (hc : check p = true) :
    ∀ f ∈ X.fans O p, f.Valid p := by
  intro f hf
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hf
  exact X.fanValid O p hc a

def twiceCount := tot all (fun a => tot (ns a) (X.mult a))
theorem countFan (O : Order) (p : Nat) :
    tot (X.fans O p) Fan.hits = X.twiceCount := by
  unfold fans twiceCount tot
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  change tot (O.neighbors a) (X.mult a) = tot (ns a) (X.mult a)
  have summ (xs ys : List V) (h : xs.Perm ys) : tot xs (X.mult a) = tot ys (X.mult a) := by
    induction h with
    | nil => rfl
    | cons x h ih => simp only [tot,List.map_cons,List.sum_cons] at *; rw [ih]
    | swap x y xs => simp only [tot,List.map_cons,List.sum_cons]; omega
    | trans _ _ h g => exact h.trans g
  exact summ _ _ (O.perm a)
#print axioms validAll
#print axioms countFan

open LinkBound RadiusMoment
def data := X.palette.flatMap (fun r => all.map (fun a =>
  (X.q a r,X.g a r-X.mixed a r)))
def stats (p : Profile) : Int × Int := (p.q,(p.g:Int)-p.e)
def Matches (xs : List Marked) := X.data.Perm ((layout (radii xs)).map stats)

theorem permSum (xs ys : List α) (f : α → Int) (h : xs.Perm ys) : tot xs f = tot ys f := by
  induction h with
  | nil => rfl
  | cons x h ih => simp only [tot,List.map_cons,List.sum_cons] at *; rw [ih]
  | swap x y xs => simp only [tot,List.map_cons,List.sum_cons]; omega
  | trans _ _ h g => exact h.trans g

omit [IsCharP K 0] in
theorem flatten (rs : List K) (f : Int × Int → Int) :
    tot (rs.flatMap (fun r => all.map (fun a => (X.q a r,X.g a r-X.mixed a r)))) f =
    tot rs (fun r => tot all (fun a => f (X.q a r,X.g a r-X.mixed a r))) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [tot,List.flatMap_cons,List.map_append,List.map_map,List.sum_append,
      List.map_cons,List.sum_cons,Function.comp_def] at *
    rw [ih]

theorem statSum (ps : List Profile) :
    tot (ps.map stats) Prod.fst = (total Profile.q ps:Int) ∧
    tot (ps.map stats) Prod.snd = (total Profile.g ps:Int)-total Profile.e ps := by
  induction ps with
  | nil => simp [tot,total]
  | cons p ps ih =>
    simp only [tot,total,List.map_cons,List.sum_cons,stats,Int.natCast_add] at *
    omega

theorem firstTotal (xs : List Marked) (matchData : X.Matches xs) :
    X.twiceCount = 2*((records xs).length:Int) := by
  have h := permSum _ _ Prod.fst matchData
  unfold data at h
  rw [X.flatten, (statSum _).1,(layoutTotals _).1,Collision37.handshake] at h
  have u (a : V) : tot (ns a) (X.mult a) = tot X.palette (X.q a) := by
    unfold mult q
    have swap (ys : List V) (rs : List K) (P : V → K → Prop) :
        tot ys (fun i => num rs (P i)) = tot rs (fun j => num ys (fun i => P i j)) := by
      simp only [numTot]; exact exchange _ _ (fun i j => if P i j then 1 else 0)
    exact swap _ _ (fun i r => X.degree a r i = 2)
  unfold twiceCount
  rw [Fan.equalSum all _ (fun a => tot X.palette (X.q a)) (fun a _ => u a),exchange]
  rw [Int.natCast_mul,show ((2:Nat):Int)=2 by rfl] at h; exact h

theorem secondTotal (xs : List Marked) (matchData : X.Matches xs) (O : Order) (p : Nat) :
    tot (X.fans O p) Fan.loss =
    (total Radius.G (radii xs):Int)-total Profile.e (layout (radii xs)) := by
  have h := permSum _ _ Prod.snd matchData
  unfold data at h
  rw [X.flatten,(statSum _).2,(layoutTotals _).2] at h
  rw [← h,exchange X.palette all (fun r a => Prod.snd (X.q a r,X.g a r-X.mixed a r))]
  simp only [fans,tot,List.map_map,Function.comp_def,Fan.loss,orderedFan,fan]
#print axioms firstTotal
#print axioms secondTotal

theorem swap (a b : V) : X.mult a b = X.mult b a := by
  by_cases h : a=b
  · subst b; rfl
  have full (u v : V) (r : K) :
      X.degree u r v = tot all (X.E u r v) := by
    have z : X.E u r v u = 0 := by simp [E,X.spec,good]
    have aux (xs : List V) : tot (xs.erase u) (X.E u r v) = tot xs (X.E u r v) := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        by_cases e : x=u
        · subst x; simp [tot,z]
        · simp [tot,e] at *
          grind
    exact aux all
  have eq (r : K) : X.degree a r b = X.degree b r a := by
    rw [full,full]
    apply Fan.equalSum
    intro i _
    have w : X.tri a b i r ↔ X.tri b a i r :=
      ⟨fun p => swapEdge (X.rotate p),fun p => swapEdge (X.rotate p)⟩
    simp only [E,w]
  simp only [mult,eq]

def collisionCount := tot all (fun a => tot all (fun b => if a<b then X.mult a b else 0))

theorem double : X.twiceCount = 2*X.collisionCount := by
  let f := fun a b => if a<b then X.mult a b else 0
  have row (a : V) : tot (ns a) (X.mult a) = tot all (f a) + tot all (fun b => f b a) := by
    let j := fun b => 1*f a b+1*f b a
    have e : tot (ns a) (X.mult a) = tot (ns a) j := by
      apply Fan.equalSum; intro b hb
      have n := (mem a b).mp hb
      have hh := X.swap a b
      unfold j f
      rcases Nat.lt_or_gt_of_ne (show a.val ≠ b.val from fun he => n (Fin.ext he.symm)) with l|l
      · have u : a < b := l
        have v : ¬ b < a := Fin.not_lt.mpr (Fin.le_of_lt u)
        simp [u,v]
      · have u : b < a := l
        have v : ¬ a < b := Fin.not_lt.mpr (Fin.le_of_lt u)
        simp [u,v,hh]
    have aux (xs : List V) : tot (xs.erase a) j = tot xs j := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        by_cases z : x=a
        · subst x; simp [tot,j,f]
        · simp [tot,z] at *
          grind
    rw [e,ns,aux]
    unfold j
    rw [linearSum _ (f a) (fun b => f b a),Int.one_mul,Int.one_mul]
  have u := Fan.equalSum all (fun a => tot (ns a) (X.mult a))
    (fun a => 1*tot all (f a)+1*tot all (fun b => f b a)) (fun a _ => by simp only [Int.one_mul,row])
  unfold twiceCount
  rw [u,linearSum _ (fun a => tot all (f a)) (fun a => tot all (fun b => f b a)),← exchange all all f]
  change 1*X.collisionCount+1*X.collisionCount=2*X.collisionCount
  omega

theorem upper : X.collisionCount ≤ 11322 := by
  have one (a : V) : tot (ns a) (X.mult a) ≤ 612 := by
    have t := mono (ns a) (X.mult a) (fun _ => 17) (by
      intro b hb
      have h := X.singles a b ((mem a b).mp hb)
      unfold num at h
      omega)
    have aux (xs : List V) : tot xs (fun _ => 17) = 17*xs.length := by
      induction xs <;> simp [tot] at * <;> omega
    rw [aux,len] at t
    exact t
  have t := mono all (fun a => tot (ns a) (X.mult a)) (fun _ => 612) (fun a _ => one a)
  have aux (xs : List V) : tot xs (fun _ => 612) = 612*xs.length := by
    induction xs <;> simp [tot] at * <;> omega
  change X.twiceCount ≤ _ at t
  rw [X.double,aux,show all.length=37 from List.length_finRange] at t
  omega
#print axioms upper

/-- The remaining representation hypotheses are separate from the construction
of the weighted fan, the count identities and the five-point argument. -/
theorem fromSites [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]
    (counter : ∀ ys : List V, ys.Nodup → ys.length = 5 → X.witness ys)
    (xs : List Marked) (unique : (records xs).Nodup) (recOK : X.Records xs)
    (matchData : X.Matches xs)
    (ts : List Tagged) (fits : (models ts).map Model.p = layout (radii xs))
    (modelsOK : X.Realizes ts)
    (vUnique : (allV ts).Nodup)
    (vRange : allV ts ⊆ LinkSlots.slots (paths rankOnly (Collision37.weights xs) 3) 3)
    (tUnique : (allT ts).Nodup)
    (localData : ∀ t ∈ ts, Nonempty (Incidence xs t))
    (f : ∀ t : Tagged, SquareTag t)
    (hu : (allSquares ts f).Nodup)
    (tw : ∀ z ∈ allSquares ts f, TwoOn xs z.1)
    (O : Order) (k : Nat) (lo : 23 ≤ k) (hi : k ≤ 37)
    (charts : TripleCharge.Charts K k ts f)
    (part : HullLoss827.Partition K (X.fans O (HullLoss827.profile k)) k (HullLoss827.profile k)) :
    HullLoss827.floorBound k ≤ X.collisionCount := by
  have hc : check (HullLoss827.profile k) = true := by
    have h := List.all_eq_true.mp certificate (k-23) (List.mem_range.mpr (by omega))
    simpa only [show 23+(k-23)=k by omega] using h
  have h := X.firstTotal xs matchData
  have lower := TripleCharge.fromFans xs unique ts fits vUnique vRange
    (X.cover xs ts counter recOK modelsOK) tUnique localData f hu tw k lo hi charts
    _ (X.validAll O _ hc) part ((X.countFan O _).trans h) (X.secondTotal xs matchData O _)
  rw [X.double] at h
  omega

#print axioms fromSites
end Config
end
end Sites827
namespace Sites827
open Collision37 LinkSlots Plane827 HullLoss827
noncomputable section
open Classical
set_option maxHeartbeats 1500000
def encode (f : V → Bool) (slot : Fin 6) : (is : List V) → Ticket is.length
  | [] => .done slot
  | i::is => .bit (f i) (encode f slot is)
def number {n : Nat} : Ticket n → Fin 6
  | .done z => z
  | .bit _ t => number t

theorem encoded (f : V → Bool) (slot : Fin 6) (is : List V) :
    trace (encode f slot is) = is.map f ∧ number (encode f slot is) = slot ∧
    read is (trace (encode f slot is)) = is.filter f := by
  induction is with
  | nil => simp [read,encode,trace,number]
  | cons i is ih =>
    rw [encode,trace,number]
    have h := ih.2.2
    rw [ih.1] at h
    simp [read,List.filter_cons,ih.1,ih.2.1,h]

def choices : List V → List (V × V)
  | [] => []
  | a::xs => xs.map (fun b => if a<b then (a,b) else (b,a)) ++ choices xs

theorem choiceMem (xs : List V) (a b : V) (h : a<b) (u : a ∈ xs) (v : b ∈ xs) :
    (a,b) ∈ choices xs := by
  induction xs with
  | nil => simp at u
  | cons x xs ih =>
    rw [choices,List.mem_append]
    rcases List.mem_cons.mp u with rfl|uu
    · left; apply List.mem_map.mpr
      exact ⟨b,(List.mem_cons.mp v).resolve_left (Ne.symm (Fin.ne_of_lt h)),by simp [h]⟩
    rcases List.mem_cons.mp v with rfl|vv
    · left; apply List.mem_map.mpr
      exact ⟨a,uu,by simp [Fin.not_lt.mpr (Fin.le_of_lt h)]⟩
    exact Or.inr (ih uu vv)

theorem six (xs : List V) (h : xs.length=4) : (choices xs).length=6 := by
  match xs with
  | a::b::c::d::ys =>
    simp at h
    simp [h,choices]
  | [] | [_] | [_,_] | [_,_,_] => simp at h

def decodeSide (t : Ticket 37) :=
  ((choices (read all (trace t)))[(number t).val]?).getD (0,0)
def other (a : V) (t : Ticket 37) :=
  if (decodeSide t).1=a then (decodeSide t).2 else (decodeSide t).1

def label (a b : V) (f : V → Bool) : Ticket 37 :=
  encode f ⟨((choices (all.filter f)).idxOf (a,b)) % 6, Nat.mod_lt _ (by decide)⟩ all

theorem labelTrace (a b : V) (f : V → Bool) :
    trace (label a b f) = all.map f ∧ read all (trace (label a b f)) = all.filter f := by
  unfold label
  exact ⟨(encoded _ _ _).1,(encoded _ _ _).2.2⟩

theorem recover (a b : V) (f : V → Bool) (h : a<b)
    (u : a ∈ all.filter f) (v : b ∈ all.filter f) (sz : (all.filter f).length=4) :
    decodeSide (label a b f) = (a,b) := by
  have ht := List.idxOf_lt_length_iff.mpr (choiceMem _ _ _ h u v)
  have hl := ht
  rw [six _ sz] at hl
  unfold decodeSide
  rw [(labelTrace _ _ _).2]
  unfold label
  have hn (i : Fin 6) : @number 37 (encode f i all) = i := (encoded f i all).2.1
  rw [hn]
  simp only [Nat.mod_eq_of_lt hl,List.getElem?_eq_getElem ht,List.getElem_idxOf,Option.getD_some]

namespace Config
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 0] (X : Config K)
def support (a b : V) (r : K) (c : V) : Bool := decide (c=a ∨ c=b ∨ X.tri a b c r)
def cert (a b : V) (r : K) := label a b (X.support a b r)
def complete (a b : V) (r : K) := (ns a).filter (testP (fun c => X.tri a b c r))
omit [IsCharP K 0] in
theorem cardinal (a b : V) (r : K) :
    ((X.complete a b r).length:Int) = X.degree a r b := by
  exact numTot _ (fun c => X.tri a b c r)

theorem belongs (a b c : V) (r : K) : c ∈ X.complete a b r ↔ X.tri a b c r := by
  simp only [complete,List.mem_filter,mem,testP,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨Ne.symm ((X.spec a b c r).mp h).1.2.1,h⟩⟩

theorem two (a b : V) (r : K) :
    X.degree a r b = 2 ↔ ∃ c e, c ≠ e ∧ X.tri a b c r ∧ X.tri a b e r := by
  have ndc : (X.complete a b r).Nodup := (nd a).sublist List.filter_sublist
  have m := X.cardinal a b r
  constructor
  · intro h
    have sz : (X.complete a b r).length=2 := by omega
    obtain ⟨c,e,he⟩ : ∃ c e, X.complete a b r = [c,e] := by
      generalize X.complete a b r = ys at sz ⊢
      match ys with
      | [] | [_] => simp at sz
      | c::e::zs => simp at sz; exact ⟨c,e,by rw [sz]⟩
    rw [he] at ndc
    exact ⟨c,e,by simpa using ndc,(X.belongs _ _ _ _).mp (by simp [he]),
      (X.belongs _ _ _ _).mp (by simp [he])⟩
  · rintro ⟨c,e,ne,h,g⟩
    have n : [c,e].Nodup := by simp [ne]
    have sub : [c,e] ⊆ X.complete a b r := by
      intro i hi
      apply (X.belongs _ _ _ _).mpr
      simp at hi; grind
    have u := n.length_le_of_subset sub
    simp only [List.length_cons,List.length_nil] at u
    have cap := X.cap a b r
    omega

theorem fourSites (a b c e : V) (r : K) (ne : c ≠ e) (h : X.tri a b c r) (g : X.tri a b e r) :
    (all.filter (X.support a b r)).length=4 ∧
    ∀ x, X.support a b r x = true ↔ x ∈ [a,b,c,e] := by
  have u := ((X.spec a b c r).mp h).1
  have v := ((X.spec a b e r).mp g).1
  have n : [a,b,c,e].Nodup := by simp [good,List.nodup_cons] at u v ⊢; grind
  have p (x : V) : X.support a b r x = true ↔ x ∈ [a,b,c,e] := by
    simp only [support,decide_eq_true_eq]
    constructor
    · rintro (rfl|rfl|z)
      · simp
      · simp
      · have := X.atMostTwo a b c e x r h g z
        simp; grind
    · intro hx; simp at hx; grind
  have t (x : V) : x ∈ all.filter (X.support a b r) ↔ x ∈ [a,b,c,e] := by
    rw [List.mem_filter,p]; simp [all]
  have no : (all.filter (X.support a b r)).Nodup :=
    (List.nodup_finRange _).sublist List.filter_sublist
  have i := no.length_le_of_subset (fun {x} hx => (t x).mp hx)
  have j := n.length_le_of_subset (fun {x} hx => (t x).mpr hx)
  exact ⟨Nat.le_antisymm i j,p⟩

theorem side (a b : V) (r : K) (lt : a<b) (h : X.degree a r b=2) :
    decodeSide (X.cert a b r) = (a,b) := by
  obtain ⟨c,e,ne,u,v⟩ := (X.two a b r).mp h
  exact recover _ _ _ lt (by simp [all,support]) (by simp [all,support])
    (X.fourSites a b c e r ne u v).1

theorem certRank (a b : V) (r : K) (h : X.degree a r b=2) :
    (X.cert a b r).rank = 4 := by
  obtain ⟨c,e,ne,u,v⟩ := (X.two a b r).mp h
  have t := (traceSize (X.cert a b r) all List.length_finRange).2
  rw [← t,cert,(labelTrace _ _ _).2,(X.fourSites a b c e r ne u v).1]
  decide

theorem injective {a b d e : V} {r s : K} (lt : a<b) (gt : d<e)
    (u : X.degree a r b=2) (v : X.degree d s e=2)
    (eq : X.cert a b r = X.cert d e s) : a=d ∧ b=e ∧ r=s := by
  have same := congrArg decodeSide eq
  rw [X.side a b r lt u,X.side d e s gt v] at same
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
  obtain ⟨c,j,_,h,_⟩ := (X.two a b r).mp u
  have hx := congrArg (fun t => read all (trace t)) eq
  simp only [cert,(labelTrace _ _ _).2] at hx
  have hm : c ∈ all.filter (X.support a b s) := by
    rw [← hx]; simp [all,support,h]
  have z := _root_.of_decide_eq_true (List.mem_filter.mp hm).2
  obtain ⟨g,i⟩ := (X.spec a b c r).mp h
  have hs : X.tri a b c s := z.resolve_left (Ne.symm g.2.1) |>.resolve_left (Ne.symm g.2.2)
  exact ⟨rfl,rfl,i.symm.trans ((X.spec a b c s).mp hs).2⟩

end Config

variable {α β : Type}
theorem uniqueBlocks (xs : List α) (f : α → List β) (nd : xs.Nodup)
    (localN : ∀ a ∈ xs, (f a).Nodup)
    (sep : ∀ a ∈ xs, ∀ b ∈ xs, ∀ t ∈ f a, t ∈ f b → a=b) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨localN a (by simp),ih d (fun x hx => localN x (by simp [hx]))
      (fun x hx y hy => sep x (by simp [hx]) y (by simp [hy])),?_⟩
    intro t ht u hu eq
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp hu
    subst u
    exact n ((sep a (by simp) b (by simp [hb]) t ht h).symm ▸ hb)

theorem blockLength (xs : List α) (f : α → List β) :
    ((xs.flatMap f).length:Int) = tot xs (fun x => ((f x).length:Int)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [tot,List.flatMap_cons,List.map_cons,List.sum_cons,List.length_append,Int.natCast_add] at *
    rw [ih]

namespace Config
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 0] (X : Config K)
def one (a b : V) (r : K) : List (Ticket 37) :=
  if X.degree a r b=2 then [X.cert a b r] else []
def onSide (a b : V) := if a<b then X.palette.flatMap (X.one a b) else []
def atSite (a : V) := all.flatMap (X.onSide a)
def tickets := all.flatMap X.atSite

omit [IsCharP K 0] in
theorem oneMem (a b : V) (r : K) (t : Ticket 37) :
    t ∈ X.one a b r ↔ X.degree a r b=2 ∧ t=X.cert a b r := by
  unfold one; split <;> simp_all
theorem blockMem (a b : V) (t : Ticket 37) :
    t ∈ X.onSide a b ↔ a<b ∧ ∃ r, X.degree a r b=2 ∧ t=X.cert a b r := by
  unfold onSide
  split
  next l =>
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨r,_,m⟩; exact ⟨l,r,(X.oneMem a b r t).mp m⟩
    · rintro ⟨_,r,h,eq⟩
      obtain ⟨c,e,_,u,_⟩ := (X.two a b r).mp h
      have m := (X.paletteSpec a b c).2
      rw [((X.spec a b c r).mp u).2] at m
      exact ⟨r,m,(X.oneMem _ _ _ _).mpr ⟨h,eq⟩⟩
  next l => simp [l]

theorem onSideUnique (a b : V) : (X.onSide a b).Nodup := by
  unfold onSide
  split
  next l =>
    apply uniqueBlocks _ _ (X.paletteSpec a b b).1
    · intro r _; unfold one; split <;> simp
    · intro r _ s _ t m n
      obtain ⟨u,i⟩ := (X.oneMem _ _ _ _).mp m
      obtain ⟨v,j⟩ := (X.oneMem _ _ _ _).mp n
      exact (X.injective l l u v (i.symm.trans j)).2.2
  next => simp

theorem recoverBlock {a b : V} {t : Ticket 37} (h : t ∈ X.onSide a b) :
    decodeSide t = (a,b) ∧ t.rank=4 := by
  obtain ⟨lt,r,u,rfl⟩ := (X.blockMem _ _ _).mp h
  exact ⟨X.side _ _ _ lt u,X.certRank _ _ _ u⟩

theorem uniqueTickets : X.tickets.Nodup := by
  apply uniqueBlocks _ _ (List.nodup_finRange _)
  · intro a _
    apply uniqueBlocks _ _ (List.nodup_finRange _)
    · exact fun b _ => X.onSideUnique a b
    · intro b _ c _ t u v
      exact (Prod.mk.inj ((X.recoverBlock u).1.symm.trans (X.recoverBlock v).1)).2
  · intro a _ b _ t u v
    obtain ⟨_,_,hu⟩ := List.mem_flatMap.mp u
    obtain ⟨_,_,hv⟩ := List.mem_flatMap.mp v
    exact (Prod.mk.inj ((X.recoverBlock hu).1.symm.trans (X.recoverBlock hv).1)).1

theorem lengthTickets : (X.tickets.length:Int) = X.collisionCount := by
  unfold tickets collisionCount
  rw [blockLength]
  apply Fan.equalSum
  intro a _
  unfold atSite
  rw [blockLength]
  apply Fan.equalSum
  intro b _
  unfold onSide
  split
  next l =>
    rw [blockLength,mult,numTot]
    apply Fan.equalSum
    intro r _
    unfold one; split <;> simp_all
  next => simp
#print axioms uniqueTickets
#print axioms lengthTickets

theorem rankTickets (t : Ticket 37) (m : t ∈ X.tickets) : t.rank=4 := by
  obtain ⟨_,_,u⟩ := List.mem_flatMap.mp m
  obtain ⟨_,_,v⟩ := List.mem_flatMap.mp u
  exact (X.recoverBlock v).2

def cube := Ticket.hist 37 X.tickets

theorem layer : X.cube.layer 4 6 := Ticket.valid _ _ X.uniqueTickets X.rankTickets

theorem shadow :
    5*(X.cube.present.up.support.toNat:Int) ≤ 149*X.collisionCount+46620 := by
  obtain ⟨_,sh,m⟩ := Shadow37.Cube.count X.cube X.layer
  have eq : X.cube.mass.toNat=X.tickets.length := by
    rw [cube,Ticket.mass,Int.toNat_natCast]
  rw [← X.lengthTickets]
  omega

theorem ticket {a b c e : V} {r : K} (ne : c ≠ e)
    (u : X.tri a b c r) (v : X.tri a b e r) :
    ∃ t ∈ X.tickets, other a t = b ∧
      (decodeSide t = (a,b) ∨ decodeSide t = (b,a)) ∧
      ∀ x, x ∈ read all (trace t) ↔ x ∈ [a,b,c,e] := by
  have build (i j : V) (lt : i<j) (h : X.tri i j c r) (g : X.tri i j e r) :
      ∃ t ∈ X.tickets, decodeSide t = (i,j) ∧
        ∀ x, x ∈ read all (trace t) ↔ x ∈ [i,j,c,e] := by
    have d := (X.two i j r).mpr ⟨c,e,ne,h,g⟩
    have m := (X.blockMem i j (X.cert i j r)).mpr ⟨lt,r,d,rfl⟩
    refine ⟨X.cert i j r,List.mem_flatMap.mpr ⟨i,List.mem_finRange _,
      List.mem_flatMap.mpr ⟨j,List.mem_finRange _,m⟩⟩,X.side i j r lt d,?_⟩
    intro x
    rw [cert,(labelTrace _ _ _).2,List.mem_filter,(X.fourSites i j c e r ne h g).2]
    simp [all]
  have ab := ((X.spec a b c r).mp u).1.1
  rcases Nat.lt_or_gt_of_ne (show a.val ≠ b.val from fun he => ab (Fin.ext he)) with l|l
  · obtain ⟨t,m,h,g⟩ := build a b l u v
    exact ⟨t,m,by simp [other,h],Or.inl h,g⟩
  · obtain ⟨t,m,h,g⟩ := build b a l (swapEdge (X.rotate u)) (swapEdge (X.rotate v))
    refine ⟨t,m,by simp [other,h,Ne.symm ab],Or.inr h,?_⟩
    intro x; rw [g]; simp; grind

theorem traceEq (t : Ticket 37) (f : V → Prop)
    (h : ∀ x, x ∈ read all (trace t) ↔ f x) :
    trace t = all.map (fun x => decide (f x)) := by
  let g := fun x => decide (f x)
  have size := (traceSize t all List.length_finRange).1
  have iff (x : V) : x ∈ read all (all.map g) ↔ f x := by
    have z := encoded g 0 all
    rw [← z.1,z.2.2,List.mem_filter]
    simp [all,g]
  have sub1 : read all (trace t) ⊆ read all (all.map g) :=
    fun {x} hx => (iff x).mpr ((h x).mp hx)
  have sub2 : read all (all.map g) ⊆ read all (trace t) :=
    fun {x} hx => (h x).mpr ((iff x).mp hx)
  have n (p : Path) := (sub all p).nodup (List.nodup_finRange _)
  exact (inclBits all (trace t) (all.map g) (List.nodup_finRange _)
    (size.trans List.length_finRange.symm) (List.length_map g) sub1).1
    (Nat.le_antisymm ((n _).length_le_of_subset sub1) ((n _).length_le_of_subset sub2))
#print axioms shadow
#print axioms ticket

theorem cleanBits (p : Path) (h : p ∈ paths blank X.cube.present.up 5) :
    ¬ X.bad (read all p) := by
  rintro ⟨a,b,c,e,r,abc,he,ne,u,v⟩
  obtain ⟨t,mt,_,_,subt⟩ := X.ticket ne u v
  have n : all.length=37 := List.length_finRange
  obtain ⟨five,z,l⟩ := decode _ p 5 all n h
  obtain ⟨sz,rk⟩ := traceSize t all n
  have rank := X.rankTickets t mt
  have inc : read all (trace t) ⊆ read all p := by
    intro x hx
    have hm := (subt x).mp hx
    simp at hm; unfold contained at abc; grind
  have ex := (inclBits all (trace t) p (List.nodup_finRange _) (sz.trans n.symm)
    (l.trans n.symm) inc).2 (by omega)
  have po := covered _ t mt p ex
  unfold cube at z
  omega

theorem directCover (ts : List Tagged)
    (counter : ∀ ys : List V, ys.Nodup → ys.length = 5 → X.witness ys)
    (modelsOK : X.Realizes ts) :
    LinkSlots.slots (paths blank X.cube.present.up 5) 2 ⊆ allP ts := by
  intro z hz
  obtain ⟨p,hp,m⟩ := List.mem_flatMap.mp hz
  obtain ⟨slot,_,rfl⟩ := List.mem_map.mp m
  obtain ⟨five,_,lenp⟩ := decode _ p 5 all List.length_finRange hp
  have sz : (read all p).length = 5 := by omega
  have no := X.cleanBits p hp
  have cnt := counter _ ((sub all p).nodup (List.nodup_finRange _)) sz
  obtain ⟨a,b,c,d,e,r,h,h'⟩ := X.coverage sz cnt no
  obtain ⟨t,ht,i,j,L,R,ib,ic,jd,je,actual,adj,fst,snd,diff⟩ :=
    modelsOK p lenp a b c d e r h.1 h.2.1 h.2.2.1 h.2.2.2.1
  have on (u v : Fin t.1.p.m) (ok : t.1.graph.free u v=1) :
      t.2.pair u v ∈ allP ts := by
    exact List.mem_flatMap.mpr ⟨t,ht,List.mem_flatMap.mpr ⟨u,List.mem_finRange _,
      List.mem_flatMap.mpr ⟨v,List.mem_finRange _,by simp [ok]⟩⟩⟩
  have ch : slot=(t.2.pair i j).2 ∨ slot=(t.2.pair j i).2 := by omega
  rcases ch with eq|eq
  · rw [eq,←fst]; exact on i j (X.lineFree h t i j L R ib ic jd je actual adj)
  · rw [eq,←snd]; exact on j i (X.lineFree h' t j i L R jd je ib ic actual adj)

def endpoint (b c x : V) := x=b ∨ x=c
structure LinkView (t : Tagged) where
  a : V
  r : K
  L : Fin t.1.p.m → V
  R : Fin t.1.p.m → V
  actual : ∀ i, X.tri a (L i) (R i) r
  simple : ∀ i j, (∀ x, endpoint (L i) (R i) x ↔ endpoint (L j) (R j) x) → i=j
  meet : ∀ i j, t.1.graph.a i j = 1 →
    ∃ b, endpoint (L i) (R i) b ∧ endpoint (L j) (R j) b
  tag : ∀ i j k, t.1.graph.a i j = 1 → t.1.graph.a i k = 1 →
    t.1.graph.a j k = 1 → (t.2.triangle i j k).1 =
      fourPath a (endpoint (L i) (R i)) (endpoint (L j) (R j))

namespace LinkView
variable {X} {t : Tagged} (v : X.LinkView t)
def ends (i : Fin t.1.p.m) := endpoint (v.L i) (v.R i)

omit [IsCharP K 0] in
theorem orient (i : Fin t.1.p.m) (b : V) (m : v.ends i b) :
    ∃ c, X.tri v.a b c v.r ∧ ∀ x, v.ends i x ↔ x=b ∨ x=c := by
  rcases m with h|h
  · subst b; exact ⟨v.R i,v.actual i,fun _ => Iff.rfl⟩
  · subst b; exact ⟨v.L i,swapEdge (v.actual i),fun _ => or_comm⟩

omit [IsCharP K 0] in
theorem separate {i j : Fin t.1.p.m} {b c e : V} (ne : i ≠ j)
    (u : ∀ x, v.ends i x ↔ x=b ∨ x=c) (w : ∀ x, v.ends j x ↔ x=b ∨ x=e) : c ≠ e := by
  intro h; subst e
  exact ne (v.simple i j (fun x => (u x).trans (w x).symm))

theorem noStar (i j k : Fin t.1.p.m) (b : V) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hi : v.ends i b) (hj : v.ends j b) (hk : v.ends k b) : False := by
  obtain ⟨_,u,f⟩ := v.orient i b hi
  obtain ⟨_,w,g⟩ := v.orient j b hj
  obtain ⟨_,z,h⟩ := v.orient k b hk
  exact (X.atMostTwo _ _ _ _ _ _ u w z).elim (v.separate ij f g)
    (fun s => s.elim (v.separate ik f h) (v.separate jk g h))

theorem meetTicket (i j : Fin t.1.p.m) (ij : t.1.graph.a i j = 1) :
    ∃ s ∈ X.tickets, v.ends i (other v.a s) ∧ v.ends j (other v.a s) ∧
      trace s = fourPath v.a (v.ends i) (v.ends j) := by
  have ne : i ≠ j := by rintro rfl; rw [t.1.graph.loopless] at ij; contradiction
  obtain ⟨b,hi,hj⟩ := v.meet i j ij
  obtain ⟨c,u,f⟩ := v.orient i b hi
  obtain ⟨e,w,g⟩ := v.orient j b hj
  obtain ⟨s,m,h,_,q⟩ := X.ticket (v.separate ne f g) u w
  refine ⟨s,m,h.symm ▸ hi,h.symm ▸ hj,?_⟩
  rw [traceEq s (fun x => x=v.a ∨ v.ends i x ∨ v.ends j x) (by intro x; rw [q,f,g]; simp; grind)]
  unfold fourPath all; apply List.map_congr_left; intro x _; apply Bool.eq_iff_iff.mpr; simp
end LinkView
#print axioms directCover
#print axioms LinkView.noStar
#print axioms LinkView.meetTicket

def Cycle (p : Path) := ∃ a b c e f r, [a,b,c,e,f].Nodup ∧
  X.tri a b c r ∧ X.tri a c e r ∧ X.tri a e f r ∧ X.tri a f b r ∧
  p=all.map (fun x => decide (x ∈ [b,c,e,f]))

omit [IsCharP K 0] in
theorem liftCircle {a b c : V} {u : Pt K} {r : K} (h : good a b c)
    (w : on3 (X.pt a) (X.pt b) (X.pt c) u r) : X.tri a b c r :=
  ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩,fun e => h.1 (X.inj e),fun e => h.2.1 (X.inj e),
    fun e => h.2.2 (X.inj e),u,w⟩

theorem squareTickets (p : Path) (sq : X.Cycle p) :
    ∃ t ∈ X.tickets, ∃ u ∈ X.tickets, t ≠ u ∧ trace t=p ∧ trace u=p := by
  obtain ⟨a,b,c,e,f,r,nd,h,i,j,k,rfl⟩ := sq
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false] at nd
  have be : b ≠ e := by grind
  have cf : c ≠ f := by grind
  obtain ⟨_,⟨_,_,_,w,z⟩,⟨_,_,_,y,o⟩⟩ := Plane827.square X.four
    (X.sep a b (by grind)) (X.sep a c (by grind)) (X.sep a e (by grind))
    (X.sep a f (by grind)) (fun he => be (X.inj he)) (fun he => cf (X.inj he))
    (X.general b e c be (by grind) (by grind)) (X.general c f b cf (by grind) (by grind))
    h i j k
  obtain ⟨t,mt,_,st,it⟩ := X.ticket cf (X.liftCircle (by unfold good; grind) w)
    (X.liftCircle (by unfold good; grind) z)
  obtain ⟨u,mu,_,su,iu⟩ := X.ticket be (X.liftCircle (by unfold good; grind) y)
    (X.liftCircle (by unfold good; grind) o)
  refine ⟨t,mt,u,mu,by grind,?_,?_⟩
  · rw [traceEq t (fun x => x ∈ [b,c,e,f]) (by intro x; rw [it]; simp; grind)]
    apply List.map_congr_left; intro x _; apply Bool.eq_iff_iff.mpr; simp
  · rw [traceEq u (fun x => x ∈ [b,c,e,f]) (by intro x; rw [iu]; simp; grind)]
    apply List.map_congr_left; intro x _; apply Bool.eq_iff_iff.mpr; simp

omit [IsCharP K 0] in
theorem LinkView.two {X : Config K} {t : Tagged} (v : X.LinkView t)
    (i : Fin t.1.p.m) (x y z : V) (a : v.ends i x) (b : v.ends i y) (c : v.ends i z)
    (n : x ≠ y) : z=x ∨ z=y := by
  unfold LinkView.ends endpoint at *; grind
#print axioms squareTickets

open LinkBound RadiusMoment Shadow37
open TripleCharge (three threeRecords surplus auxMass usePrice Charts)
theorem triangleThree {t : Tagged} (h : X.LinkView t)
    (i j k : Fin t.1.p.m) (ij : t.1.graph.a i j = 1)
    (ik : t.1.graph.a i k = 1) (jk : t.1.graph.a j k = 1) :
    (t.2.triangle i j k).1 ∈ paths three (X.cube) 4 := by
  have neq (u v : Fin t.1.p.m) (e : t.1.graph.a u v = 1) : u ≠ v := by
    rintro rfl
    rw [t.1.graph.loopless] at e
    contradiction
  have ns := h.noStar i j k
  have no := fun v => ns v (neq _ _ ij) (neq _ _ ik) (neq _ _ jk)
  obtain ⟨b,hb,bi,bj,eb⟩ := h.meetTicket i j ij
  obtain ⟨c,hc,ci,ck,ec⟩ := h.meetTicket i k ik
  obtain ⟨d,hd,dj,dk,ed⟩ := h.meetTicket j k jk
  have bc : b ≠ c := by rintro rfl; exact no _ bi bj ck
  have bd : (other h.a) b ≠ (other h.a) d := fun e => no _ bi bj (e.symm ▸ dk)
  have cd : (other h.a) c ≠ (other h.a) d := fun e => no _ ci (e.symm ▸ dj) ck
  rw [h.tag i j k ij ik jk]
  have unions (v : Graph37.V) :
      (h.ends k v → h.ends i v ∨ h.ends j v) ∧
      (h.ends j v → h.ends i v ∨ h.ends k v) ∧
      (h.ends i v → h.ends j v ∨ h.ends k v) := by
    have left : h.ends k v → h.ends i v ∨ h.ends j v := by
      intro hv
      rcases h.two k _ _ v ck dk hv cd with rfl | rfl
      · exact Or.inl ci
      · exact Or.inr dj
    have right : h.ends j v → h.ends i v ∨ h.ends k v := by
      intro hv
      rcases h.two j _ _ v bj dj hv bd with rfl | rfl
      · exact Or.inl bi
      · exact Or.inr dk
    have mid : (other h.a) b ≠ (other h.a) c := fun e => no _ bi bj (e.symm ▸ ck)
    refine ⟨left,right,?_⟩
    intro hv
    rcases h.two i _ _ v bi ci hv mid with rfl | rfl
    · exact Or.inl bj
    · exact Or.inr ck
  change fourPath h.a (h.ends i) (h.ends j) ∈ paths three X.cube 4
  rw [← eb]
  refine threeRecords _ b c d hb hc hd bc (fun e => bd (congrArg (other h.a) e))
    (fun e => cd (congrArg (other h.a) e)) ?_ ?_ 4
  · rw [eb,ec]
    unfold fourPath
    apply congrArg (fun f : Graph37.V → Bool => (List.finRange 37).map f)
    funext v
    have := unions v
    grind
  · rw [eb,ed]
    unfold fourPath
    apply congrArg (fun f : Graph37.V → Bool => (List.finRange 37).map f)
    funext v
    have := unions v
    grind

theorem allThree (ts : List Tagged)
    (h : ∀ t ∈ ts, Nonempty (X.LinkView t)) :
    ∀ z ∈ allT ts, z.1 ∈ paths three (X.cube) 4 := by
  intro z hz
  obtain ⟨t,ht,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hz
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hi
  obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp hj
  split at hk
  · rename_i e
    obtain rfl := List.mem_singleton.mp hk
    obtain ⟨hts⟩ := h t ht
    apply X.triangleThree hts i j k
    all_goals
      have a := t.1.graph.binary i j
      have b := t.1.graph.binary i k
      have c := t.1.graph.binary j k
      grind
  · simp at hk

def J := (paths three (X.cube) 4).length
def H := (X.cube).multi.toNat

theorem triangleCap (ts : List Tagged)
    (hu : (allT ts).Nodup) (h : ∀ t ∈ ts, Nonempty (X.LinkView t)) :
    triples (models ts) ≤ 24*(X.J : Int) := by
  have sub : allT ts ⊆ LinkSlots.slots (paths three (X.cube) 4) 24 := by
    intro z hz
    exact List.mem_flatMap.mpr ⟨z.1,X.allThree ts h z hz,
      List.mem_map.mpr ⟨z.2,List.mem_finRange _,rfl⟩⟩
  have hv := hu.length_le_of_subset sub
  rw [slotSize] at hv
  have ht := (sizes ts).2.2
  unfold J
  omega
theorem capacity [LE K] [LT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] (k : Nat) (lo : 23 ≤ k)
    (ts : List Tagged) (f : ∀ t : Tagged, SquareTag t)
    (hu : (allSquares ts f).Nodup)
    (tw : ∀ z ∈ allSquares ts f, X.Cycle z.1)
    (charts : Charts K k ts f) :
    opposites (models ts) ≤ 56*((X.cube).multi.toNat : Int) := by
  let widen (p : Path × Fin 56) : Path × Fin 132 := (p.1,⟨p.2.val,by omega⟩)
  have sub : allSquares ts f ⊆ (LinkSlots.slots (paths multiTest (X.cube) 4) 56).map widen := by
    intro z hz
    obtain ⟨pos,neg,i,n,r,hp,hn,size,cap⟩ := charts z hz
    have h := apexCount pos neg k i n hp hn size cap
    let idx : Fin 56 := ⟨z.2.val,by omega⟩
    refine List.mem_map.mpr ⟨(z.1,idx),?_,rfl⟩
    obtain ⟨a,ha,b,hb,ne,ea,eb⟩ := X.squareTickets _ (tw z hz)
    have hh := twoRecords _ a b ha hb ne (ea.trans eb.symm) 4
    rw [ea] at hh
    exact List.mem_flatMap.mpr ⟨z.1,hh,List.mem_map.mpr ⟨idx,List.mem_finRange _,rfl⟩⟩
  have h := hu.length_le_of_subset sub
  rw [List.length_map,slotSize] at h
  have hv := (pathSizes (X.cube) 4).2.1
  rw [← allSquareSize ts f]
  omega

theorem sideTotals (ts : List Tagged)
    (fits : X.data.Perm (((models ts).map Model.p).map stats))
    (O : Order) (p : Nat) :
    total Profile.q ((models ts).map Model.p) = 2*X.tickets.length ∧
    tot (X.fans O p) Fan.loss = (total Profile.g ((models ts).map Model.p):Int)-
      total Profile.e ((models ts).map Model.p) := by
  constructor
  · have h := permSum _ _ Prod.fst fits
    unfold data at h
    rw [X.flatten, (statSum _).1] at h
    have u (a : V) : tot (ns a) (X.mult a) = tot X.palette (X.q a) := by
      unfold mult q
      have flip (ys : List V) (rs : List K) (P : V → K → Prop) :
          tot ys (fun i => num rs (P i)) = tot rs (fun j => num ys (fun i => P i j)) := by
        simp only [numTot]; exact exchange _ _ (fun i j => if P i j then 1 else 0)
      exact flip _ _ (fun i r => X.degree a r i = 2)
    have double := X.double
    unfold twiceCount at double
    rw [Fan.equalSum all _ (fun a => tot X.palette (X.q a)) (fun a _ => u a),exchange,
      ← X.lengthTickets] at double
    have eq : (total Profile.q ((models ts).map Model.p):Int) = 2*(X.tickets.length:Int) :=
      h.symm.trans double
    omega
  · have h := permSum _ _ Prod.snd fits
    unfold data at h
    rw [X.flatten,(statSum _).2] at h
    rw [← h,exchange X.palette all (fun r a => Prod.snd (X.q a r,X.g a r-X.mixed a r))]
    simp only [fans,tot,List.map_map,Function.comp_def,Fan.loss,orderedFan,fan]

theorem totalM (a : V) : tot X.palette (X.m a) = 630 := by
  have equ := Fan.equalSum X.palette (fun r => 2*X.m a r)
    (fun r => tot (ns a) (X.degree a r)) (fun r _ => X.handshake a r)
  rw [HullLoss827.scale,exchange] at equ
  have aux (xs : List V) : tot xs (fun _ => 35) = 35*xs.length := by
    induction xs <;> simp [tot] at * <;> omega
  have z := Fan.equalSum (ns a) (fun b => tot X.palette (fun r => X.degree a r b))
    (fun _ => 35) (fun b m => X.all35 a b ((mem _ _).mp m))
  rw [z,aux,len] at equ
  omega

theorem size (ts : List Tagged)
    (fitM : (all.flatMap (fun a => X.palette.map (X.m a))).Perm
      (((models ts).map Model.p).map (fun p => (p.m:Int)))) :
    total Profile.m ((models ts).map Model.p) = 23310 := by
  have h := permSum _ _ id fitM
  have u (xs : List V) :
      tot (xs.flatMap (fun a => X.palette.map (X.m a))) id = 630*xs.length := by
    induction xs with
    | nil => simp [tot]
    | cons a xs ih =>
      have q := X.totalM a
      simp only [tot,List.flatMap_cons,List.map_append,List.map_map,Function.comp_def,
        id_eq,List.sum_append,List.length_cons,Int.natCast_add,Int.natCast_one] at *
      change (X.palette.map (X.m a)).sum + _ = _
      rw [q,ih]; omega
  have v (ys : List Profile) :
      tot (ys.map (fun p => (p.m:Int))) id = (total Profile.m ys:Int) := by
    induction ys <;> simp_all only [tot,total,List.map_cons,List.sum_cons,List.map_nil,
      List.sum_nil,id_eq,Int.natCast_add,Int.natCast_zero]
  rw [u,v,show all.length=37 from List.length_finRange] at h
  omega

theorem modelPrice (ys : List Model)
    (sz : total Profile.m (ys.map Model.p) = 23310)
    (hq : total Profile.q (ys.map Model.p) = 2*X.tickets.length)
    (cv : 2*(X.cube.missed:Int) ≤ ordered ys)
    (triangles : triples ys ≤ 24*(X.J:Int))
    (sq : opposites ys ≤ 56*(X.cube.multi.toNat:Int)) :
    4568760 + 5*((total Profile.g (ys.map Model.p):Int)-total Profile.e (ys.map Model.p)) ≤
      876*(X.tickets.length:Int) := by
  have z := sharpSum ys
  rw [hq] at z
  obtain ⟨eq,sh,_⟩ := Shadow37.Cube.count X.cube X.layer
  have mx : X.cube.mass.toNat=X.tickets.length := by
    rw [cube,Ticket.mass,Int.toNat_natCast]
  have extra := surplus X.cube 4 X.layer
  have nonneg := (Shadow37.Cube.indicator _ 4
    (Shadow37.Cube.witnesses _ 4 X.layer).1).2
  have pos := (Shadow37.Cube.witnesses _ 4 X.layer).2.1
  have mass : X.cube.present.mass.toNat + X.H + X.J ≤ X.tickets.length := by
    rw [← mx]
    exact auxMass _ _ _ _ nonneg pos extra
  exact usePrice _ _ _ _ _ _ _ _ _ _ _ _ eq sh mass (by omega) cv triangles sq z

theorem orderArithmetic (a b : Nat) (c u : Int) (h : 2*a ≤ b) (hp : (b:Int)=u) (h5 : (a:Int)=c) : 2*(c.toNat:Int) ≤ u := by omega

theorem fromLabels [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]
    (counter : ∀ ys : List V, ys.Nodup → ys.length = 5 → X.witness ys)
    (ts : List Tagged)
    (fits : X.data.Perm (((models ts).map Model.p).map stats))
    (fitM : (all.flatMap (fun a => X.palette.map (X.m a))).Perm
      (((models ts).map Model.p).map (fun p => (p.m:Int))))
    (modelsOK : X.Realizes ts)
    (tUnique : (allT ts).Nodup)
    (views : ∀ t ∈ ts, Nonempty (X.LinkView t))
    (f : ∀ t : Tagged, SquareTag t)
    (hu : (allSquares ts f).Nodup)
    (cycles : ∀ z ∈ allSquares ts f, X.Cycle z.1)
    (O : Order) (k : Nat) (lo : 23 ≤ k) (hi : k ≤ 37)
    (charts : Charts K k ts f)
    (part : HullLoss827.Partition K (X.fans O (HullLoss827.profile k)) k (HullLoss827.profile k)) :
    HullLoss827.floorBound k ≤ X.collisionCount := by
  have hc : check (HullLoss827.profile k) = true := by
    have h := List.all_eq_true.mp certificate (k-23) (List.mem_range.mpr (by omega))
    simpa only [show 23+(k-23)=k by omega] using h
  obtain ⟨hq,loss⟩ := X.sideTotals ts fits O (HullLoss827.profile k)
  have cv : 2*(X.cube.missed:Int) ≤ ordered (models ts) := by
    have h := (noDup _ (LinkSlots.distinct blank X.cube.present.up 5) 2).length_le_of_subset
      (X.directCover ts counter modelsOK)
    rw [slotSize] at h
    have hp := (sizes ts).2.1
    have h5 := (pathSizes X.cube.present.up 5).1
    unfold Cube.missed
    exact orderArithmetic _ _ _ _ h hp h5
  have high := X.modelPrice _ (X.size ts fitM) hq cv (X.triangleCap ts tUnique views)
    (X.capacity k lo ts f hu cycles charts)
  have low := HullLoss827.weightedBound k lo hi _ (X.validAll O _ hc) part
  rw [X.countFan,X.double,loss,← Int.mul_assoc,Int.mul_comm _ 2] at low
  rw [X.lengthTickets] at high
  have h := List.all_eq_true.mp HullLoss827.ranges (k-23) (List.mem_range.mpr (by omega))
  simp only [show 23+(k-23)=k by omega,decide_eq_true_eq] at h
  exact HullLoss827.combine _ _ _ _ _ _ (by omega) (by omega) low high

#print axioms totalM
#print axioms fromLabels
end Config
end
end Sites827

namespace Shadow37.Cube
variable {n : Nat}
theorem lowerFive (x : Cube n) (k c : Int) (h : x.layer k c) :
    11*x.mass ≤ dot x x + 30*slots n k := by
  induction x generalizing k with
  | leaf a =>
    simp only [layer, dot, mass, slots] at *
    rcases h with rfl | ⟨rfl,_⟩
    · split <;> decide
    simp only [if_true]
    by_cases small : a ≤ 5
    · have h := Int.mul_nonneg (show 0 ≤ 5-a by omega) (show 0 ≤ 6-a by omega)
      grind
    · have h := Int.mul_nonneg (show 0 ≤ a-5 by omega) (show 0 ≤ a-6 by omega)
      grind
  | fork a b ia ib =>
    simp only [layer, dot, mass] at *
    rw [pascal]
    have := ia k h.1
    have := ib (k-1) h.2
    omega
theorem shadowFive (x : Cube 37) (h : x.layer 4 1) :
    5*x.up.support.toNat ≤ 125*x.mass.toNat + 30*7770 := by
  obtain ⟨hu,hd⟩ := liftLayer x 4 h
  have bal := balance x 4 1 h
  have I := indicator x 4 h
  have U := upper x.up 5 hu
  have D := lowerFive x.down 3 37 hd
  rw [triples] at D
  omega
end Shadow37.Cube

namespace Sites827.Config
open Shadow37 LinkSlots Lean.Grind
noncomputable section
variable {K : Type} [Field K] [IsCharP K 0] (X : Config K)
def cleanPaths := paths blank X.cube.present.up 5
def families := X.cleanPaths.map (read all)

theorem familyArithmetic (a b c d : Nat) (e f : Int) (eq : 435897=a+f.toNat)
    (bound : b+c ≤ d) (sh : 5*a ≤ 125*b+30*7770)
    (old : 5*(a:Int) ≤ 149*e+46620) (top : e ≤ 11322) (cnt : (d:Int)=e)
    {n : Nat} (h : (n:Int)=f) : 106227 ≤ n ∧ (e ≤ 5967 → 248757 ≤ n) := by omega

theorem cleanCount : 106227 ≤ X.families.length ∧
    (X.collisionCount ≤ 5967 → 248757 ≤ X.families.length) := by
  have d := (Cube.witnesses _ 4 X.layer).1
  obtain ⟨eq,_,bound⟩ := Cube.count _ X.layer
  have sh := Cube.shadowFive _ d
  have mx : X.cube.mass.toNat=X.tickets.length := by
    rw [cube,Collision37.Ticket.mass,Int.toNat_natCast]
  rw [mx] at bound
  have old := X.shadow
  have top := X.upper
  have cnt := X.lengthTickets
  have h := (pathSizes X.cube.present.up 5).1
  unfold families cleanPaths
  rw [List.length_map]
  unfold Cube.missed at eq
  exact familyArithmetic _ _ _ _ _ _ eq bound sh old top cnt h

theorem cleanData (ys : List V) (m : ys ∈ X.families) :
    ys.Nodup ∧ ys.length=5 ∧ ¬ X.bad ys := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp m
  have h := (decode _ p 5 all List.length_finRange hp).1
  exact ⟨(sub all p).nodup (List.nodup_finRange _),by omega,X.cleanBits _ hp⟩

theorem differentSets : X.families.Pairwise (fun a b => ¬a ⊆ b) := by
  unfold families
  rw [List.pairwise_map]
  have n : X.cleanPaths.Nodup := LinkSlots.distinct _ _ _
  apply List.Pairwise.imp_of_mem _ n
  intro p q hp hq ne incl
  obtain ⟨u,_,l⟩ := decode _ p 5 all List.length_finRange hp
  obtain ⟨v,_,k⟩ := decode _ q 5 all List.length_finRange hq
  exact ne ((inclBits all p q (List.nodup_finRange _)
    (l.trans List.length_finRange.symm) (k.trans List.length_finRange.symm) incl).1 (by omega))

theorem manyClean : ∃ sets : List (List V), 106227 ≤ sets.length ∧
    sets.Pairwise (fun a b => ¬a ⊆ b) ∧
    ∀ ys ∈ sets, ys.Nodup ∧ ys.length=5 ∧ ¬ X.bad ys :=
  ⟨X.families,X.cleanCount.1,X.differentSets,X.cleanData⟩

theorem manyFree (counter : ∀ ys : List V, ys.Nodup → ys.length = 5 → X.witness ys) :
    ∃ sets : List (List V), 106227 ≤ sets.length ∧
      sets.Pairwise (fun a b => ¬a ⊆ b) ∧
      ∀ ys ∈ sets, ys.Nodup ∧ ys.length=5 ∧ ¬ X.bad ys ∧
        ∃ a b c d e r, X.free ys a b c d e r ∧ X.free ys a d e b c r := by
  obtain ⟨sets,sz,pw,h⟩ := X.manyClean
  refine ⟨sets,sz,pw,?_⟩
  intro ys m
  obtain ⟨n,l,no⟩ := h ys m
  exact ⟨n,l,no,X.coverage l (counter ys n l) no⟩
#print axioms manyClean
#print axioms manyFree
end
end Sites827.Config
namespace Sites827
open HullLoss827 LinkSlots Plane827
noncomputable section
open Classical
set_option maxHeartbeats 1500000
abbrev Edge := V × V
def norm (i j : V) : Edge := if i<j then (i,j) else (j,i)
theorem normSwap (i j : V) : norm i j = norm j i := by
  unfold norm; split <;> split <;> grind
theorem normFirst (i j : V) : (norm i j).1=i ∨ (norm i j).1=j := by
  unfold norm; split <;> simp
theorem normNe {b c e : V} (ne : c ≠ e) : norm b c ≠ norm b e := by
  unfold norm; split <;> split <;> grind

def separate (x y : Edge) : Prop :=
  x.1 ≠ y.1 ∧ x.1 ≠ y.2 ∧ x.2 ≠ y.1 ∧ x.2 ≠ y.2
def flipCode (x y : Edge) : Fin 2 := if x.1<y.1 ∨ (x.1=y.1 ∧ x.2<y.2) then 0 else 1
theorem flipDiff (x y : Edge) (ne : x ≠ y) : flipCode x y ≠ flipCode y x := by
  unfold flipCode
  split <;> split <;> grind

def point (x y : Edge) := if x.1=y.1 ∨ x.1=y.2 then x.1 else x.2
theorem recPoint (b c e : V) (ne : c ≠ e) :
    point (norm b c) (norm b e) = b := by
  unfold norm point; split <;> split <;> simp <;> grind
theorem touchNorm (b c e : V) : ¬ separate (norm b c) (norm b e) := by
  unfold norm separate; split <;> split <;> simp

variable {α β : Type}
def pairsOf (es : List α) := es.flatMap (fun x =>
  (es.filter (fun y => decide (x ≠ y))).map (fun y => (x,y)))

theorem inPairs {es : List α} {x y : α}
    (a : x ∈ es) (b : y ∈ es) (ne : x ≠ y) : (x,y) ∈ pairsOf es := by
  exact List.mem_flatMap.mpr ⟨x,a,List.mem_map.mpr ⟨y,List.mem_filter.mpr
    ⟨b,by simp [ne]⟩,rfl⟩⟩

theorem filteredLen (xs : List α) (f : α → Bool) :
    (xs.filter f).length + (xs.filter (fun x => !f x)).length = xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih => cases h : f a <;> simp [h] <;> omega

theorem pairCount (es : List α) (nd : es.Nodup) :
    ((pairsOf es).length : Int) = (es.length:Int)*(es.length-1:Int) := by
  have count (x : α) (hx : x ∈ es) :
      ((es.filter (fun y => decide (x ≠ y))).length:Int) = (es.length:Int)-1 := by
    have s := single es nd x hx
    have m := filteredLen es (fun y => decide (x ≠ y))
    have q := numTot es (fun y => x=y)
    unfold num at q
    simp only [ne_eq,decide_not,Bool.not_not] at m ⊢
    rw [s] at q
    exact (show ∀ i j k : Nat, i+j=k → (j:Int)=1 → (i:Int)=(k:Int)-1 from by intros; omega) _ _ _ m q
  unfold pairsOf
  rw [blockLength]
  have z (xs : List α) : tot xs (fun _ => (es.length:Int)-1) =
      (xs.length:Int)*(es.length-1:Int) := by
    induction xs <;> simp_all only [tot,List.map_nil,List.sum_nil,List.map_cons,List.sum_cons,
      List.length_nil,List.length_cons,Int.natCast_zero,Int.natCast_add,Int.natCast_one] <;> grind
  rw [← z es]
  apply Fan.equalSum
  intro x hx
  rw [List.length_map,count x hx]

theorem both {x y : Edge} (ne : x ≠ y) (i : Fin 2) :
    flipCode x y=i ∨ flipCode y x=i := by
  have := flipDiff x y ne
  omega

namespace Config
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 0] (X : Config K)
def row (a : V) (r : K) (i : V) := (ns a).flatMap (fun j =>
  if i<j ∧ X.tri a i j r then [(i,j)] else [])
def edges (a : V) (r : K) := (ns a).flatMap (X.row a r)
def disj (a : V) (r : K) := (pairsOf (X.edges a r)).filter
  (fun t => decide (separate t.1 t.2))
def touching (a : V) (r : K) := (pairsOf (X.edges a r)).filter
  (fun t => !decide (separate t.1 t.2))

omit [IsCharP K 0] in
theorem rowCount (a : V) (r : K) (i : V) :
    ((X.row a r i).length:Int) = tot (ns a) (fun j => if i<j then X.E a r i j else 0) := by
  unfold row
  rw [blockLength]
  apply Fan.equalSum
  intro j _
  unfold E
  split <;> simp_all <;> grind
omit [IsCharP K 0] in
theorem edgeCount (a : V) (r : K) : ((X.edges a r).length:Int) = X.m a r := by
  unfold edges m
  rw [blockLength]
  exact Fan.equalSum _ _ _ (fun i _ => X.rowCount a r i)

omit [IsCharP K 0] in
theorem rowSpec {a i : V} {r : K} {t : Edge} (m : t ∈ X.row a r i) : t.1=i := by
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp m
  split at hj <;> simp_all

omit [IsCharP K 0] in
theorem edgesUnique (a : V) (r : K) : (X.edges a r).Nodup := by
  apply uniqueBlocks _ _ (nd a)
  · intro i _
    apply uniqueBlocks _ _ (nd a)
    · intro j _; split <;> simp
    · intro j _ k _ t ht hk
      split at ht <;> split at hk <;> simp_all
  · intro i _ j _ t h g
    exact (X.rowSpec h).symm.trans (X.rowSpec g)

theorem edgeMem {a i j : V} {r : K} (h : X.tri a i j r) : norm i j ∈ X.edges a r := by
  have add (b c : V) (g : X.tri a b c r) (lt : b<c) : (b,c) ∈ X.edges a r := by
    have u := ((X.spec a b c r).mp g).1
    exact List.mem_flatMap.mpr ⟨b,(mem _ _).mpr (Ne.symm u.1),List.mem_flatMap.mpr
      ⟨c,(mem _ _).mpr (Ne.symm u.2.1),by simp [lt,g]⟩⟩
  have ne := ((X.spec a i j r).mp h).1.2.2
  unfold norm
  split
  next l => exact add i j h l
  next l => exact add j i (swapEdge h) (by grind)

def tagTouch (p : Edge × Edge) : V × Fin 2 := (point p.1 p.2,flipCode p.1 p.2)

theorem touchBound (a : V) (r : K) :
    2*X.q a r ≤ (X.touching a r).length := by
  let ys := (ns a).filter (testP (fun b => X.degree a r b=2))
  have n : ys.Nodup := (nd a).sublist List.filter_sublist
  have incl : (ys.flatMap (fun b => [(b,(0:Fin 2)),(b,1)])) ⊆
      (X.touching a r).map tagTouch := by
    intro z hz
    obtain ⟨b,hb,hz⟩ := List.mem_flatMap.mp hz
    have hh := (List.mem_filter.mp hb).2
    simp only [testP,decide_eq_true_eq] at hh
    obtain ⟨c,e,ne,h,g⟩ := (X.two a b r).mp hh
    have first : z.1=b := by simp at hz; grind
    have add (i j : V) (d : i ≠ j) (u : X.tri a b i r) (v : X.tri a b j r)
        (f : flipCode (norm b i) (norm b j) = z.2) : z ∈ (X.touching a r).map tagTouch := by
      refine List.mem_map.mpr ⟨(norm b i,norm b j),List.mem_filter.mpr
        ⟨inPairs (X.edgeMem u) (X.edgeMem v) (normNe d),by simp [touchNorm]⟩,?_⟩
      exact Prod.ext ((recPoint b i j d).trans first.symm) f
    rcases both (normNe (b:=b) ne) z.2 with f|f
    · exact add c e ne h g f
    · exact add e c (Ne.symm ne) g h f
  have ndp : (ys.flatMap (fun b => [(b,(0:Fin 2)),(b,1)])).Nodup := by
    apply uniqueBlocks _ _ n
    · intro i _; simp
    · intro i _ j _ z u v; simp at u v; grind
  have sz (xs : List V) : (xs.flatMap (fun b => [(b,(0:Fin 2)),(b,1)])).length=2*xs.length := by
    induction xs <;> simp_all only [List.flatMap_cons,List.flatMap_nil,List.length_append,
      List.length_nil,List.length_cons] <;> omega
  have le := ndp.length_le_of_subset incl
  rw [sz,List.length_map] at le
  change 2*(ys.length:Int) ≤ _
  omega

def pathTag (a : V) (x y : Edge) : Path :=
  all.map (fun v => decide (v ∈ [a,x.1,x.2,y.1,y.2]))
def orderTag (a : V) (p : Edge × Edge) : Path × Fin 2 :=
  (pathTag a p.1 p.2,flipCode p.1 p.2)

theorem pathCode (p : Path) (sz : p.length=37) (a b c d e : V)
    (u : ∀ i, i ∈ read all p ↔ i ∈ [a,b,c,d,e]) :
    pathTag a (norm b c) (norm d e)=p := by
  let f := fun v => decide (v ∈ [a,(norm b c).1,(norm b c).2,(norm d e).1,(norm d e).2])
  have t := encoded f 0 all
  have eq (i : V) : i ∈ read all (all.map f) ↔ i ∈ read all p := by
    rw [← t.1,t.2.2,List.mem_filter,u]
    unfold f norm
    split <;> split <;> simp [all] <;> grind
  have h : read all (all.map f) ⊆ read all p := fun {i} m => (eq i).mp m
  have k : read all p ⊆ read all (all.map f) := fun {i} m => (eq i).mpr m
  have n (q : Path) := (sub all q).nodup (List.nodup_finRange _)
  exact (inclBits all (all.map f) p (List.nodup_finRange _) (List.length_map f)
    (sz.trans List.length_finRange.symm) h).1
      (Nat.le_antisymm ((n _).length_le_of_subset h) ((n _).length_le_of_subset k))

theorem disjointNorm {a b c d e : V} (nd5 : [a,b,c,d,e].Nodup) :
    separate (norm b c) (norm d e) := by
  simp [List.nodup_cons] at nd5
  unfold norm separate
  split <;> split <;> simp <;> grind

def pool (a : V) (r : K) := (X.disj a r).map (orderTag a)
def allPools := all.flatMap (fun a => X.palette.flatMap (X.pool a))

theorem inPool {p : Path} {a b c d e : V} {r : K} {j : Fin 2} (sz : p.length=37)
    (u : X.free (read all p) a b c d e r)
    (ord : flipCode (norm b c) (norm d e)=j) : (p,j) ∈ X.allPools := by
  obtain ⟨nd5,w,h,g,_⟩ := u
  have m := (X.paletteSpec a b c).2
  rw [((X.spec a b c r).mp h).2] at m
  have sep := disjointNorm nd5
  have n : norm b c ≠ norm d e := fun q => sep.1 (congrArg Prod.fst q)
  exact List.mem_flatMap.mpr ⟨a,List.mem_finRange _,List.mem_flatMap.mpr
    ⟨r,m,List.mem_map.mpr ⟨(norm b c,norm d e),List.mem_filter.mpr
      ⟨inPairs (X.edgeMem h) (X.edgeMem g) n,by simp [sep]⟩,
      Prod.ext (pathCode p sz a b c d e w) ord⟩⟩⟩

def Counter := ∀ ys : List V, ys.Nodup → ys.length = 5 → X.witness ys

theorem poolCover (bad : X.Counter) :
    2*X.families.length ≤ X.allPools.length := by
  have incl : LinkSlots.slots X.cleanPaths 2 ⊆ X.allPools := by
    intro z hz
    obtain ⟨p,hp,m⟩ := List.mem_flatMap.mp hz
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
    obtain ⟨five,_,l⟩ := decode _ p 5 all List.length_finRange hp
    have sz : (read all p).length = 5 := by omega
    have cnt := bad _ ((sub all p).nodup (List.nodup_finRange _)) sz
    obtain ⟨a,b,c,d,e,r,u,v⟩ := X.coverage sz cnt (X.cleanBits p hp)
    have n : norm b c ≠ norm d e := fun q => (disjointNorm u.1).1 (congrArg Prod.fst q)
    rcases both n j with h|h
    · exact X.inPool l u h
    · exact X.inPool l v h
  have ndp : X.cleanPaths.Nodup := LinkSlots.distinct _ _ _
  have h := (noDup _ ndp 2).length_le_of_subset incl
  rw [slotSize] at h
  unfold families
  rw [List.length_map]
  exact h
#print axioms poolCover
#print axioms touchBound

theorem poolBound (a : V) (r : K) :
    ((X.pool a r).length:Int) + 2*X.q a r ≤ X.m a r*(X.m a r-1) := by
  have n := X.edgesUnique a r
  have p := pairCount _ n
  rw [X.edgeCount] at p
  have s := filteredLen (pairsOf (X.edges a r)) (fun t => decide (separate t.1 t.2))
  change (X.disj a r).length+(X.touching a r).length = _ at s
  have b := X.touchBound a r
  unfold pool
  rw [List.length_map]
  omega

theorem limits (a : V) (r : K) :
    0 ≤ X.m a r ∧ 0 ≤ X.q a r ∧ X.q a r ≤ 36 ∧ 2*X.m a r ≤ 36+X.q a r := by
  obtain ⟨s,t,u⟩ := bin (ns a) (X.degree a r) (fun i _ => X.cap a i r)
  rw [len] at u
  have h := X.handshake a r
  unfold q
  unfold num at *
  omega

def loss (a : V) (r : K) : Int :=
  34*X.m a r + 32*X.q a r - 2*((X.pool a r).length:Int)

theorem localLoss (a : V) (r : K) :
    36*X.q a r-X.q a r*X.q a r ≤ 2*X.loss a r := by
  obtain ⟨m,q,_,cap⟩ := X.limits a r
  have z := Int.mul_nonneg (show 0 ≤ 36+X.q a r-2*X.m a r by omega)
    (show 0 ≤ 2*X.m a r+X.q a r by omega)
  have := X.poolBound a r
  unfold loss
  grind

theorem fullDeg (a b : V) (r : K) :
    X.degree a r b = tot all (X.E a r b) := by
  have z : X.E a r b a = 0 := by simp [E,X.spec,good]
  have aux (xs : List V) : tot (xs.erase a) (X.E a r b) = tot xs (X.E a r b) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases e : x=a
      · subst x; simp [tot,z]
      · simp [tot,e] at *
        grind
  exact aux all

theorem chordSym (a b : V) (r : K) : X.degree a r b = X.degree b r a := by
  rw [X.fullDeg,X.fullDeg]
  apply Fan.equalSum
  intro i _
  have w : X.tri a b i r ↔ X.tri b a i r :=
    ⟨fun p => swapEdge (X.rotate p),fun p => swapEdge (X.rotate p)⟩
  simp only [E,w]

theorem chordSelf (a : V) (r : K) : X.degree a r a = 0 := by
  have z (xs : List V) : tot xs (X.E a r a) = 0 := by
    induction xs with
    | nil => rfl
    | cons b ys ih =>
      have u : X.E a r a b=0 := by simp [E,X.spec,good]
      simp only [tot,List.map_cons,List.sum_cons,u,Int.zero_add] at *
      exact ih
  exact z _

def repeated (r : K) : Graph37.Graph where
  edge a b := if X.degree a r b = 2 then 1 else 0
  binary := by intros; split <;> simp
  symm := by intro i j; rw [X.chordSym i j r]
  loopless := by intro i; simp [X.chordSelf]

theorem repDegree (a : V) (r : K) : (X.repeated r).d a = X.q a r := by
  let f := (X.repeated r).edge a
  have z : f a=0 := (X.repeated r).loopless a
  have aux (xs : List V) : tot (xs.erase a) f = tot xs f := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases e : x=a
      · subst x; simp [tot,z]
      · simp [tot,e] at *
        grind
  change tot all f = _
  rw [← aux,q,numTot]
  apply Fan.equalSum
  intro b _
  simp only [f,repeated]
  split <;> simp_all

def Q (r : K) := tot all (fun a => X.q a r)
def G (r : K) := tot all (fun a => X.loss a r)
def heavy (r : K) : Int := if 686 ≤ X.Q r then 1 else 0

theorem numBound (q g z : Int) (b : 0 ≤ q ∧ q ≤ 36*((37:Nat):Int))
    (h : 36*q+(-1)*z ≤ 2*g) (m : 72*z ≤ 1260*q+q*q) :
    0 ≤ q ∧ q ≤ 1332 ∧ q*(1332-q) ≤ 144*g := by
  rw [Int.mul_sub,Int.mul_comm q 1332]
  omega

theorem graphBound (D : Graph37.Graph) (f g : V → Int)
    (eq : ∀ a, D.d a = f a) (lim : ∀ a, 0 ≤ f a ∧ f a ≤ 36)
    (ll : ∀ a, 36*f a-f a*f a ≤ 2*g a) :
    0 ≤ tot all f ∧ tot all f ≤ 1332 ∧
    tot all f*(1332-tot all f) ≤ 144*tot all g := by
  let sq := fun a => f a*f a
  have t := mono all (fun a => 36*f a + (-1)*sq a) (fun a => 2*g a)
    (fun a _ => by have := ll a; unfold sq; omega)
  rw [linearSum _ f sq,scale] at t
  have m := D.moment
  change 72*tot all (fun i => D.d i * D.d i) ≤ 1260*tot all D.d + tot all D.d*tot all D.d at m
  rw [funext eq] at m
  have b (xs : List V) : 0 ≤ tot xs f ∧ tot xs f ≤ 36*xs.length := by
    clear m t
    induction xs with
    | nil => simp [tot]
    | cons a xs ih =>
      have h := lim a
      simp only [tot,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_one] at *
      omega
  have bound := b all
  rw [show all.length=37 from List.length_finRange] at bound
  exact numBound (tot all f) (tot all g) (tot all sq) bound t m

theorem radiusBound (r : K) : 0 ≤ X.Q r ∧ X.Q r ≤ 1332 ∧
    X.Q r*(1332-X.Q r) ≤ 144*X.G r :=
  graphBound (X.repeated r) (fun a => X.q a r) (fun a => X.loss a r)
    (fun a => X.repDegree a r) (fun a => ⟨(X.limits a r).2.1,(X.limits a r).2.2.1⟩)
    (fun a => X.localLoss a r)

theorem splitNum (q g : Int) (h : 0 ≤ q ∧ q ≤ 1332 ∧ q*(1332-q) ≤ 144*g) :
    646*q + (-860472)*(if 686 ≤ q then 1 else 0) ≤ 144*g ∧
    913752*(if 686 ≤ q then 1 else 0) + (-686)*q ≤ 144*g := by
  obtain ⟨l,u,b⟩ := h
  have pos := Int.mul_nonneg l (show 0 ≤ 1332-q by omega)
  split
  next =>
    have := Int.mul_nonneg (show 0 ≤ q-686 by omega) (show 0 ≤ 1332-q by omega)
    grind
  next =>
    have := Int.mul_nonneg l (show 0 ≤ 686-q by omega)
    grind

theorem piece (r : K) :
    646*X.Q r + (-860472)*X.heavy r ≤ 144*X.G r ∧
    913752*X.heavy r + (-686)*X.Q r ≤ 144*X.G r := by
  exact splitNum _ _ (X.radiusBound r)

theorem qTotal : tot X.palette X.Q = 2*X.collisionCount := by
  have u (a : V) : tot (ns a) (X.mult a) = tot X.palette (X.q a) := by
    unfold mult q
    have flip (ys : List V) (rs : List K) (P : V → K → Prop) :
        tot ys (fun i => num rs (P i)) = tot rs (fun j => num ys (fun i => P i j)) := by
      simp only [numTot]; exact exchange _ _ (fun i j => if P i j then 1 else 0)
    exact flip _ _ (fun i r => X.degree a r i = 2)
  have h := X.double
  unfold twiceCount at h
  rw [Fan.equalSum all _ (fun a => tot X.palette (X.q a)) (fun a _ => u a),exchange] at h
  exact h

theorem globalLoss :
    646*(2*X.collisionCount) + (-860472)*tot X.palette X.heavy ≤ 144*tot X.palette X.G ∧
    913752*tot X.palette X.heavy + (-686)*(2*X.collisionCount) ≤ 144*tot X.palette X.G := by
  rw [← X.qTotal,← linearSum,← linearSum,← scale]
  exact ⟨mono _ _ _ (fun r _ => (X.piece r).1),mono _ _ _ (fun r _ => (X.piece r).2)⟩

theorem energy (a : V) :
    tot X.palette (X.loss a) =
      34*630+32*tot X.palette (X.q a)-2*((X.palette.flatMap (X.pool a)).length:Int) := by
  rw [blockLength]
  have z := linearSum X.palette (fun r => 34*X.m a r+32*X.q a r)
    (fun r => ((X.pool a r).length:Int)) 1 (-2)
  rw [linearSum X.palette (X.m a) (X.q a),X.totalM,Int.one_mul] at z
  have eq := Fan.equalSum X.palette (X.loss a)
    (fun r => 1*(34*X.m a r+32*X.q a r)+(-2)*((X.pool a r).length:Int))
    (by intro r _; unfold loss; omega)
  rw [eq,z]; omega

theorem energySum {α β : Type} (xs : List α) (f g : α → Int) (p : α → List β)
    (step : ∀ a, f a = 34*630+32*g a-2*((p a).length:Int)) :
    tot xs f = 34*630*(xs.length:Int)+32*tot xs g-2*((xs.flatMap p).length:Int) := by
  induction xs with
  | nil => simp [tot]
  | cons a xs ih =>
    have h := step a
    simp only [tot,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,
       Int.natCast_one,List.flatMap_cons,List.length_append] at *
    omega

theorem energyTotal : tot X.palette X.G =
    34*23310+32*(2*X.collisionCount)-2*(X.allPools.length:Int) := by
  have t := energySum all (fun a => tot X.palette (X.loss a)) (fun a => tot X.palette (X.q a))
    (fun a => X.palette.flatMap (X.pool a)) X.energy
  rw [exchange all X.palette X.loss, exchange all X.palette X.q,show all.length=37 from List.length_finRange] at t
  change tot X.palette X.G = 34*630*((37:Nat):Int)+32*tot X.palette X.Q-2*(X.allPools.length:Int) at t
  rw [X.qTotal] at t
  exact t

theorem cutoff (S G H : Int) (L E P : Nat) (cv : 435897=L+E)
    (sh : 5*(L:Int)≤149*S+46620) (cover : 2*E ≤ P)
    (energy : G=34*23310+32*(2*S)-2*(P:Int))
    (loss : 646*(2*S)+(-860472)*H ≤144*G ∧ 913752*H+(-686)*(2*S)≤144*G) :
    5005 ≤ S := by
  have cost : 4568760+5*G ≤916*S := by omega
  by_cases h : H ≤ 7 <;> omega

theorem necessary (bad : X.Counter) : 5005 ≤ X.collisionCount := by
  have mm : X.families.length = X.cube.missed := by
    have h := (pathSizes X.cube.present.up 5).1
    unfold families cleanPaths Shadow37.Cube.missed
    rw [List.length_map,← h,Int.toNat_natCast]
  have cover := X.poolCover bad
  rw [mm] at cover
  exact cutoff _ _ _ _ _ _ (Shadow37.Cube.count X.cube X.layer).1 X.shadow cover X.energyTotal X.globalLoss

theorem rainbow (small : X.collisionCount ≤ 5004) :
    ∃ ys : List V, ys.Nodup ∧ ys.length=5 ∧ ¬X.witness ys := by
  apply Classical.byContradiction
  intro n
  have bad : X.Counter := by
    intro ys nd sz
    exact Classical.byContradiction (fun h => n ⟨ys,nd,sz,h⟩)
  have := X.necessary bad
  omega

theorem boundedSum {α : Type} (xs : List α) (f : α → Int) (b : Int)
    (h : ∀ a, f a ≤ b) : tot xs f ≤ b*(xs.length:Int) := by
  induction xs with
  | nil => simp [tot]
  | cons a xs ih =>
    have u := h a
    simp only [tot,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,
      Int.natCast_one] at *
    grind

theorem poolCap (M : Int) (cap : ∀ a r, r ∈ X.palette → X.m a r ≤ M) :
    (X.allPools.length:Int)+4*X.collisionCount ≤ (M-1)*23310 := by
  let f := fun a => ((X.palette.flatMap (X.pool a)).length:Int)+2*tot X.palette (X.q a)
  have row (a : V) : f a ≤ (M-1)*630 := by
    unfold f
    rw [blockLength,← X.totalM a,← scale X.palette (X.m a)]
    have t := linearSum X.palette (fun r => ((X.pool a r).length:Int)) (X.q a) 1 2
    rw [Int.one_mul] at t
    rw [← t]
    apply mono
    intro r hr
    rw [Int.one_mul]
    have h := X.poolBound a r
    have := Int.mul_nonneg (X.limits a r).1 (Int.sub_nonneg.mpr (cap a r hr))
    grind
  have b := boundedSum all f _ row
  rw [show all.length=37 from List.length_finRange] at b
  have eq := linearSum all (fun a => ((X.palette.flatMap (X.pool a)).length:Int))
    (fun a => tot X.palette (X.q a)) 1 2
  simp only [Int.one_mul] at eq
  rw [← blockLength,exchange all X.palette X.q] at eq
  change tot all f = (X.allPools.length:Int)+2*tot X.palette X.Q at eq
  rw [X.qTotal] at eq
  rw [eq] at b
  omega

theorem impossibleSmall (P E L W U T : Nat) (S : Int) (b : (P:Int)+4*S ≤ (12-1)*23310)
    (cv : 2*E ≤ P) (sh : 5*L ≤ 125*W+30*7770) (eq : 435897=L+E)
    (bound : W+U ≤ T) (top : S ≤ 11322) (cnt : (T:Int)=S) : False := by omega

theorem largeLink (bad : X.Counter) :
    ∃ a r, r ∈ X.palette ∧ 13 ≤ X.m a r := by
  apply Classical.byContradiction
  intro n
  have b := X.poolCap 12 (by
    intro a r hr
    exact Int.le_of_not_gt (fun h => n ⟨a,r,hr,by omega⟩))
  have cv := X.poolCover bad
  have sh := Shadow37.Cube.shadowFive _ (Shadow37.Cube.witnesses _ 4 X.layer).1
  obtain ⟨eq,_,bound⟩ := Shadow37.Cube.count _ X.layer
  have mx : X.cube.mass.toNat=X.tickets.length := by
    rw [cube,Collision37.Ticket.mass,Int.toNat_natCast]
  rw [mx] at bound
  have mm : X.families.length = X.cube.missed := by
    have h := (pathSizes X.cube.present.up 5).1
    unfold families cleanPaths Shadow37.Cube.missed
    rw [List.length_map,← h,Int.toNat_natCast]
  rw [mm] at cv
  have top := X.upper
  have cnt := X.lengthTickets
  exact impossibleSmall _ _ _ _ _ _ _ b cv sh eq bound top cnt

theorem largeLinkSmall (bad : X.Counter) (small : X.collisionCount ≤ 5967) :
    ∃ a r, r ∈ X.palette ∧ 24 ≤ X.m a r := by
  apply Classical.byContradiction
  intro n
  have b := X.poolCap 23 (by
    intro a r hr
    exact Int.le_of_not_gt (fun h => n ⟨a,r,hr,by omega⟩))
  have cv := X.poolCover bad
  have low := X.necessary bad
  have many := X.cleanCount.2 small
  omega

#print axioms necessary
#print axioms rainbow
#print axioms largeLink
#print axioms largeLinkSmall
end Config
end
end Sites827
open LinkSlots
namespace Plane827
open Lean.Grind
noncomputable section
set_option maxHeartbeats 1500000
variable {K : Type} [Field K] [IsCharP K 0]
def dotAt (a b c : Pt K) := (a.1-c.1)*(b.1-c.1)+(a.2-c.2)*(b.2-c.2)
def cotS (a b c : Pt K) := dotAt a b c / area a b c

theorem cotCenter {a b c o : Pt K} {r : K} (p : on3 a b c o r)
    (n : noncol a b c) (ab : d a b ≠ 0) :
    cotS a b c = 2*area a b o / d a b := by
  have na : area a b c ≠ 0 := by unfold noncol at n; unfold area; grind
  have h : dotAt a b c*d a b = 2*area a b o*area a b c := by
    unfold on3 d at p
    unfold dotAt d area
    grind
  unfold cotS
  grind

theorem notFlat {a b u v : Pt K} {r : K} (ab : d a b ≠ 0)
    (uv : u ≠ v) (au : d a u=r) (bu : d b u=r) (av : d a v=r) (bv : d b v=r) :
    area a b u ≠ 0 := by
  have h := chord ab uv au bu av bv
  intro z
  unfold balanced at h
  unfold area at z
  unfold d at *
  have t := linear (a.1-b.1) (a.2-b.2) (-(a.2-b.2)) (a.1-b.1)
    (u.1-v.1) (u.2-v.2) (by grind) (by grind) (by grind)
  exact uv (Prod.ext (by grind) (by grind))

theorem cotPair {X : Pt K → Prop} (gp : NoFour X) {a b c e : Pt K} {r : K}
    (ab : d a b ≠ 0) (p : edge X a b c r) (q : edge X a b e r)
    (ne : c ≠ e) (n : noncol a b c) (m : noncol a b e) :
    cotS a b c ≠ 0 ∧ cotS a b c = -cotS a b e := by
  obtain ⟨u,hu⟩ := p.2.2.2.2.2.2
  obtain ⟨v,hv⟩ := q.2.2.2.2.2.2
  have t := reflectAt gp ab p q ne hu hv
  have uv : u ≠ v := by
    intro eq
    subst v
    exact ne (gp p.1 p.2.1 p.2.2.1 q.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
      q.2.2.2.2.1 q.2.2.2.2.2.1 hu hv)
  have f := notFlat ab uv hu.1 hu.2.1 hv.1 hv.2.1
  have s : area a b u = -area a b v := by unfold balanced at t; unfold area; grind
  rw [cotCenter hu n ab,cotCenter hv m ab]
  grind
end
end Plane827

namespace Sites827.Config
open Plane827 HullLoss827 Lean.Grind
noncomputable section
open Classical
set_option maxHeartbeats 1500000
variable {K : Type} [Field K] [IsCharP K 0] (X : Config K)
def cot (a b c : V) := cotS (X.pt a) (X.pt b) (X.pt c)
theorem pairedCot {a b c e : V} {r : K} (ne : c ≠ e)
    (u : X.tri a b c r) (v : X.tri a b e r) :
    X.cot a b c ≠ 0 ∧ X.cot a b c = - X.cot a b e := by
  have i := ((X.spec a b c r).mp u).1
  have j := ((X.spec a b e r).mp v).1
  exact cotPair X.four (X.sep _ _ i.1) u v (fun eq => ne (X.inj eq))
    (X.general _ _ _ i.1 i.2.1 i.2.2) (X.general _ _ _ j.1 j.2.1 j.2.2)

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

def posCount (a b : V) := num all (fun c => good a b c ∧ 0 < X.cot a b c)
def negCount (a b : V) := num all (fun c => good a b c ∧ X.cot a b c < 0)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem charge (a b : V) (P : V → Prop)
    (hit : ∀ r, X.degree a r b=2 → ∃ c, P c ∧ X.tri a b c r) :
    X.mult a b ≤ num all P := by
  let ys := X.palette.filter (testP (fun r => X.degree a r b=2))
  let zs := all.filter (testP P)
  have n : ys.Nodup := (X.paletteSpec a b a).1.sublist List.filter_sublist
  have inc : ys ⊆ zs.map (X.rad a b) := by
    intro r hr
    have d := (List.mem_filter.mp hr).2
    simp only [testP,decide_eq_true_eq] at d
    obtain ⟨c,h,t⟩ := hit r d
    exact List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨List.mem_finRange _,by simp [testP,h]⟩,
      ((X.spec a b c r).mp t).2⟩
  have le := n.length_le_of_subset inc
  rw [List.length_map] at le
  exact Int.ofNat_le.mpr le

theorem signs (a b : V) : X.mult a b ≤ X.posCount a b ∧ X.mult a b ≤ X.negCount a b := by
  constructor
  · apply X.charge
    intro r d
    obtain ⟨c,e,ne,u,v⟩ := (X.two _ _ _).mp d
    obtain ⟨nz,h⟩ := X.pairedCot ne u v
    by_cases p : 0 < X.cot a b c
    · exact ⟨c,⟨((X.spec _ _ _ _).mp u).1,p⟩,u⟩
    · exact ⟨e,⟨((X.spec _ _ _ _).mp v).1,by grind⟩,v⟩
  · apply X.charge
    intro r d
    obtain ⟨c,e,ne,u,v⟩ := (X.two _ _ _).mp d
    obtain ⟨nz,h⟩ := X.pairedCot ne u v
    by_cases p : X.cot a b c < 0
    · exact ⟨c,⟨((X.spec _ _ _ _).mp u).1,p⟩,u⟩
    · exact ⟨e,⟨((X.spec _ _ _ _).mp v).1,by grind⟩,v⟩

theorem negDot (x y : K) (h : x/y < 0) (p : 0 < y) : x < 0 := by
  have t := OrderedRing.mul_pos (show 0 < -(x/y) by grind) p
  have n : y ≠ 0 := by grind
  have e : -(x/y)*y = -x := by grind
  grind

def left (a b c : V) := 0 < area (X.pt a) (X.pt b) (X.pt c)
def inside (a b c : V) := d (X.pt a) (X.pt c) + d (X.pt b) (X.pt c) < d (X.pt a) (X.pt b)

theorem obtuse (a b c : V) (p : X.left a b c) (h : X.cot a b c < 0) :
    X.inside a b c := by
  have g : dotAt (X.pt a) (X.pt b) (X.pt c) < 0 := negDot _ _ h p
  unfold inside d
  unfold dotAt at g
  grind

theorem disk (a b : V) :
    X.mult a b ≤ num all (fun c => good a b c ∧ (¬X.left a b c ∨ X.inside a b c)) := by
  apply Int.le_trans (X.signs a b).2
  unfold negCount
  rw [numTot,numTot]
  apply mono
  intro c _
  have f := X.obtuse a b c
  split <;> split <;> grind

/-- The decoder can be any normalized inverse cotangent with reflection symmetry.
Only the pairing law uses it. No angle-sum property is inferred from symmetry. -/
def view (F : K → K) (a b c : V) : Angle827.View K :=
  (decide (X.left a b c), F (if X.left a b c then X.cot a b c else -X.cot a b c))

omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pairedView (F : K → K) (reflect : ∀ t, F t + F (-t) = 1)
    {a b c e : V} {r : K} (ne : c ≠ e)
    (u : X.tri a b c r) (v : X.tri a b e r) :
    Angle827.mates (X.view F a b c) (X.view F a b e) := by
  have t := (X.pairedCot ne u v).2
  have z := reflect (X.cot a b e)
  have w := reflect (-X.cot a b e)
  by_cases p : X.left a b c <;> by_cases q : X.left a b e <;>
    simp [Angle827.mates,view,p,q,t] <;> grind

def allowance (a b : V) := min 17 (min (X.posCount a b) (X.negCount a b))
def budget := tot all (fun a => tot all (fun b => if a<b then X.allowance a b else 0))

theorem allowed (a b : V) (ne : b ≠ a) : X.mult a b ≤ X.allowance a b := by
  have s := X.singles a b ne
  unfold num at s
  obtain ⟨i,j⟩ := X.signs a b
  unfold allowance
  omega

theorem totalBound : X.collisionCount ≤ X.budget := by
  apply mono
  intro a _
  apply mono
  intro b _
  by_cases h : a<b
  · simp only [if_pos h]
    exact X.allowed a b (Ne.symm (Fin.ne_of_lt h))
  · simp [h]

theorem rainbowBudget (low : X.budget ≤ 5004) :
    ∃ ys : List V, ys.Nodup ∧ ys.length=5 ∧ ¬X.witness ys :=
  X.rainbow (Int.le_trans X.totalBound low)

theorem supportBound (a b : V) (side : ∀ c, good a b c → X.left a b c) :
    X.mult a b ≤ num all (fun c => good a b c ∧ X.inside a b c) := by
  apply Int.le_trans (X.disk a b)
  rw [numTot,numTot]
  apply mono
  intro c _
  have := side c
  split <;> split <;> grind

theorem emptySupport (a b : V) (side : ∀ c, good a b c → X.left a b c)
    (empty : ∀ c, good a b c → ¬ X.inside a b c) : X.mult a b = 0 := by
  have h := X.supportBound a b side
  have eq : (fun c => good a b c ∧ X.inside a b c) = (fun _ : V => False) := by
    funext c
    exact propext ⟨fun p => empty c p.1 p.2,False.elim⟩
  rw [eq] at h
  have z : num all (fun _ : V => False) = 0 := by
    have t (xs : List V) : num xs (fun _ => False) = 0 := by
      induction xs <;> simp [num] at * <;> assumption
    exact t all
  rw [z] at h
  unfold mult num
  unfold mult num at h
  omega

def straddles (a b : V) (r : K) :=
  ∃ c e, X.tri a b c r ∧ X.tri a b e r ∧ 0 < X.cot a b c ∧ X.cot a b e < 0

theorem twiceSigns (a b : V) (r : K) : X.degree a r b=2 ↔ X.straddles a b r := by
  rw [X.two]
  constructor
  · rintro ⟨c,e,ne,u,v⟩
    obtain ⟨nz,h⟩ := X.pairedCot ne u v
    by_cases p : 0 < X.cot a b c
    · exact ⟨c,e,u,v,p,by grind⟩
    · exact ⟨e,c,v,u,by grind,by grind⟩
  · rintro ⟨c,e,u,v,i,j⟩
    exact ⟨c,e,by intro h; subst e; grind,u,v⟩

theorem spokeCount (a : V) (r : K) :
    2*X.m a r - 36 ≤ num (ns a) (fun b => X.straddles a b r) := by
  have eq : (fun b => X.straddles a b r) = (fun b => X.degree a r b=2) :=
    funext (fun b => propext (X.twiceSigns a b r).symm)
  rw [eq]
  change _ ≤ X.q a r
  have h := (X.limits a r).2.2.2
  omega

theorem twelve (bad : X.Counter) (small : X.collisionCount ≤ 5967) :
    ∃ a r, r ∈ X.palette ∧ 24 ≤ X.m a r ∧
      12 ≤ num (ns a) (fun b => X.straddles a b r) := by
  obtain ⟨a,r,hr,h⟩ := X.largeLinkSmall bad small
  have t := X.spokeCount a r
  exact ⟨a,r,hr,h,by omega⟩

section Density
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def fullFlag (a : V) (r : K) : Int := if X.q a r = 36 then 1 else 0
def fullCount := tot all (fun a => tot X.palette (X.fullFlag a))

theorem defectCalc (m q p : Int) (qm : q ≤ m) (q0 : 0 ≤ q) (q1 : q ≤ 36)
    (b : 2*m ≤ 36+q) (c : p+2*q ≤ m*(m-1)) :
    q + (-36)*(if q=36 then 1 else 0) ≤ 34*m+32*q-2*p := by
  have t := Int.mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ 36+q-2*m by omega)
  split
  · have := Int.mul_nonneg (show 0 ≤ 36-m by omega) q0
    grind
  · have := Int.mul_nonneg (show 0 ≤ 35-m by omega) q0
    grind

theorem defect (a : V) (r : K) :
    X.q a r + (-36)*X.fullFlag a r ≤ X.loss a r := by
  obtain ⟨_,q0,q1,b⟩ := X.limits a r
  have w := (bin (ns a) (X.degree a r) (fun i _ => X.cap a i r)).1
  have h := X.handshake a r
  have qm : X.q a r ≤ X.m a r := by unfold q; unfold num at *; omega
  exact defectCalc _ _ _ qm q0 q1 b (X.poolBound a r)

theorem lossFull : 2*X.collisionCount-36*X.fullCount ≤ tot X.palette X.G := by
  have steps (a : V) : 1*tot X.palette (X.q a)+(-36)*tot X.palette (X.fullFlag a)
      ≤ tot X.palette (X.loss a) := by
    rw [← linearSum]
    apply mono
    intro r _
    rw [Int.one_mul]
    exact X.defect a r
  have t := mono all (fun a => 1*tot X.palette (X.q a)+(-36)*tot X.palette (X.fullFlag a))
    (fun a => tot X.palette (X.loss a)) (fun a _ => steps a)
  rw [linearSum _ (fun a => tot X.palette (X.q a)) (fun a => tot X.palette (X.fullFlag a)),
      exchange all X.palette X.q,exchange all X.palette X.loss] at t
  change 1*tot X.palette X.Q+(-36)*X.fullCount ≤ tot X.palette X.G at t
  rw [X.qTotal] at t
  omega

theorem fullCalc (S G F : Int) (L E P : Nat) (cv : 435897=L+E)
    (sh : 5*(L:Int)≤149*S+46620) (cover : 2*E ≤ P)
    (energy : G=34*23310+32*(2*S)-2*(P:Int)) (loss : 2*S-36*F ≤ G) :
    4568760 ≤ 906*S+180*F := by omega

theorem fullThreshold (bad : X.Counter) :
    4568760 ≤ 906*X.collisionCount+180*X.fullCount := by
  have mm : X.families.length = X.cube.missed := by
    have h := (pathSizes X.cube.present.up 5).1
    unfold families cleanPaths Shadow37.Cube.missed
    rw [List.length_map,← h,Int.toNat_natCast]
  have cover := X.poolCover bad
  rw [mm] at cover
  exact fullCalc _ _ _ _ _ _ (Shadow37.Cube.count X.cube X.layer).1 X.shadow cover X.energyTotal X.lossFull

theorem manyFull (bad : X.Counter) (small : X.collisionCount ≤ 5005) :
    191 ≤ X.fullCount ∧ ∃ a, 6 ≤ tot X.palette (X.fullFlag a) := by
  have t := X.fullThreshold bad
  refine ⟨by omega,?_⟩
  apply Classical.byContradiction
  intro n
  have u := boundedSum all (fun a => tot X.palette (X.fullFlag a)) 5
    (fun a => Int.le_of_not_gt (fun h => n ⟨a,by omega⟩))
  rw [show all.length=37 from List.length_finRange] at u
  change X.fullCount ≤ 5*((37:Nat):Int) at u
  omega
end Density

theorem allSigns (a : V) (r : K) :
    X.q a r = 36 ↔ ∀ b, b ≠ a → X.straddles a b r := by
  have aux (xs : List V) (P : V → Prop) :
      num xs P = (xs.length:Int) ↔ ∀ b ∈ xs, P b := by
    have le (ys : List V) : num ys P ≤ (ys.length:Int) :=
      Int.ofNat_le.mpr (List.length_filter_le _ _)
    induction xs with
    | nil => simp [num]
    | cons x xs ih =>
      have t := le xs
      by_cases h : P x
      · simp [num,h] at ih ⊢
        exact ih
      · simp [num,h] at t ⊢
        omega
  unfold q
  rw [show (36:Int) = ((ns a).length:Int) by rw [len]; rfl,aux]
  simp only [mem,X.twiceSigns]

def radiiAt (a : V) := X.palette.filter (testP (fun r => X.q a r=36))

theorem flagSize {α : Type} (xs : List α) (f : α → Int) :
    ((xs.filter (testP (fun r => f r=36))).length:Int) = tot xs (fun r => if f r=36 then 1 else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : f x = 36 <;> simp [tot,testP,h] at ih ⊢ <;> omega

theorem commonRadii (bad : X.Counter) (small : X.collisionCount ≤ 5005) :
    ∃ a rs, (rs : List K).Nodup ∧ 6 ≤ rs.length ∧
      ∀ r ∈ rs, ∀ b, b ≠ a → X.straddles a b r := by
  obtain ⟨_,a,h⟩ := X.manyFull bad small
  have eq : ((X.radiiAt a).length:Int) = tot X.palette (X.fullFlag a) :=
    flagSize X.palette (X.q a)
  refine ⟨a,X.radiiAt a,(X.paletteSpec a a a).1.sublist List.filter_sublist,by omega,?_⟩
  intro r hr
  have v := (List.mem_filter.mp hr).2
  simp only [testP,decide_eq_true_eq] at v
  exact (X.allSigns a r).mp v

theorem noFull (bad : X.Counter)
    (miss : ∀ a r, r ∈ X.palette → ∃ b, b ≠ a ∧ ¬X.straddles a b r) :
    5043 ≤ X.collisionCount := by
  have z (xs : List K) (f : K → Int) (h : ∀ r ∈ xs, f r = 0) : tot xs f=0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have hx := h x (by simp)
      have hs := ih (fun r hr => h r (by simp [hr]))
      simp [tot,hx] at hs ⊢
      exact hs
  have b := boundedSum all (fun a => tot X.palette (X.fullFlag a)) 0 (by
    intro a
    apply Int.le_of_eq
    apply z
    intro r hr
    obtain ⟨i,ne,n⟩ := miss a r hr
    exact if_neg (fun e => n ((X.allSigns a r).mp e i ne)))
  rw [Int.zero_mul] at b
  change X.fullCount ≤ 0 at b
  have := X.fullThreshold bad
  omega

#print axioms pairedView
#print axioms rainbowBudget
#print axioms supportBound
#print axioms twelve
#print axioms manyFull
#print axioms commonRadii
#print axioms noFull
end
end Sites827.Config
namespace Sites827
open HullLoss827 LinkSlots Plane827
noncomputable section
open Classical
set_option maxHeartbeats 2000000
abbrev Mark := V × V × V

namespace Config
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 0] (X : Config K)
def bothEnds (a : V) (r : K) (b c : V) :=
  X.tri a b c r ∧ X.degree a r b=2 ∧ X.degree a r c=2
def requests (a : V) (r : K) :=
  (ns a).flatMap (fun b => ((ns a).filter (testP (X.bothEnds a r b))).map (fun c => (a,b,c)))
def marks := all.flatMap (fun a => X.palette.flatMap (X.requests a))

omit [IsCharP K 0] in
theorem reqSpec {a : V} {r : K} {z : Mark} (h : z ∈ X.requests a r) :
    z.1=a ∧ X.bothEnds a r z.2.1 z.2.2 := by
  obtain ⟨b,_,m⟩ := List.mem_flatMap.mp h
  obtain ⟨c,u,rfl⟩ := List.mem_map.mp m
  exact ⟨rfl,of_decide_eq_true (List.mem_filter.mp u).2⟩

theorem marksUnique : X.marks.Nodup := by
  apply uniqueBlocks _ _ (List.nodup_finRange _)
  · intro a _
    apply uniqueBlocks _ _ (X.paletteSpec a a a).1
    · intro r _
      apply uniqueBlocks _ _ (nd a)
      · intro b _
        rw [List.Nodup,List.pairwise_map]
        apply List.Pairwise.imp _ ((nd a).sublist List.filter_sublist)
        intro i j h e; exact h (Prod.mk.inj (Prod.mk.inj e).2).2
      · intro b _ c _ z u v
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp u
        obtain ⟨j,_,e⟩ := List.mem_map.mp v
        exact (Prod.mk.inj (Prod.mk.inj e).2).1.symm
    · intro r _ s _ z u v
      exact ((X.spec _ _ _ _).mp (X.reqSpec u).2.1).2.symm.trans
        ((X.spec _ _ _ _).mp (X.reqSpec v).2.1).2
  · intro a _ b _ z u v
    obtain ⟨_,_,p⟩ := List.mem_flatMap.mp u
    obtain ⟨_,_,q⟩ := List.mem_flatMap.mp v
    exact (X.reqSpec p).1.symm.trans (X.reqSpec q).1

def fromTwo (a : V) (r : K) (b c : V) :=
  if X.degree a r b=2 then X.E a r b c else 0

omit [IsCharP K 0] in
theorem fromTotal (a : V) (r : K) :
    tot (ns a) (fun b => tot (ns a) (X.fromTwo a r b)) = 2*X.q a r := by
  rw [q,numTot,← scale]
  apply Fan.equalSum
  intro b _
  by_cases h : X.degree a r b=2
  · rw [if_pos h,Int.mul_one,← h]
    apply Fan.equalSum
    intro c _; simp [fromTwo,h]
  · have z (xs : List V) : tot xs (X.fromTwo a r b) = 0 := by
      induction xs <;> simp_all [tot,fromTwo]
    rw [z,if_neg h,Int.mul_zero]

theorem requestBound (a : V) (r : K) :
    4*X.q a r ≤ ((X.requests a r).length:Int)+2*X.m a r := by
  let ys := ns a
  let f := X.fromTwo a r
  let g := X.E a r
  let k := fun b c => if X.bothEnds a r b c then (1:Int) else 0
  have t := mono ys (fun b => 1*tot ys (f b)+1*tot ys (fun c => f c b))
    (fun b => 1*tot ys (k b)+1*tot ys (g b)) (by
      intro b _
      rw [← linearSum,← linearSum]
      apply mono
      intro c _
      unfold f fromTwo k g
      rw [X.symm a c b r]
      unfold E bothEnds
      split <;> split <;> split <;> split <;> grind)
  rw [linearSum ys (fun b => tot ys (f b)) (fun b => tot ys (fun c => f c b)),
    linearSum ys (fun b => tot ys (k b)) (fun b => tot ys (g b)),← exchange ys ys f] at t
  have h : ((X.requests a r).length:Int) = tot ys (fun b => tot ys (k b)) := by
    rw [requests,blockLength]
    apply Fan.equalSum
    intro b _
    rw [List.length_map]
    exact numTot _ (X.bothEnds a r b)
  have s : tot ys (fun b => tot ys (f b)) = 2*X.q a r := X.fromTotal a r
  have u : tot ys (fun b => tot ys (g b)) = 2*X.m a r := (X.handshake a r).symm
  rw [s,u,← h] at t
  omega

theorem costNum (q m p w : Int) (qm : q ≤ m) (q0 : 0 ≤ q) (q1 : q ≤ 36)
    (b : 2*m ≤ 36+q) (c : p+2*q ≤ m*(m-1))
    (z : 0 ≤ w) (t : 4*q ≤ w+2*m) :
    2*q ≤ 34*m+32*q-2*p+w := by
  have u := Int.mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ 36+q-2*m by omega)
  by_cases h : m ≤ 34
  · have := Int.mul_nonneg (show 0 ≤ 34-m by omega) q0
    grind
  · have : m=35 ∨ m=36 := by omega
    rcases this with rfl|rfl <;> omega

theorem costReq (a : V) (r : K) :
    2*X.q a r ≤ X.loss a r + ((X.requests a r).length:Int) := by
  obtain ⟨_,q0,q1,b⟩ := X.limits a r
  have w := (bin (ns a) (X.degree a r) (fun i _ => X.cap a i r)).1
  have h := X.handshake a r
  have qm : X.q a r ≤ X.m a r := by unfold q; unfold num at *; omega
  exact costNum _ _ _ _ qm q0 q1 b (X.poolBound a r) (by omega) (X.requestBound a r)

theorem costSum : 4*X.collisionCount ≤ tot X.palette X.G + (X.marks.length:Int) := by
  let f := fun a r => ((X.requests a r).length:Int)
  have s (a : V) : 2*tot X.palette (X.q a) ≤ 1*tot X.palette (X.loss a)+1*tot X.palette (f a) := by
    rw [← scale,← linearSum]
    apply mono
    intro r _
    rw [Int.one_mul,Int.one_mul]
    exact X.costReq a r
  have t := mono all (fun a => 2*tot X.palette (X.q a))
    (fun a => 1*tot X.palette (X.loss a)+1*tot X.palette (f a)) (fun a _ => s a)
  rw [scale,linearSum _ (fun a => tot X.palette (X.loss a)) (fun a => tot X.palette (f a)),
    exchange all X.palette X.q,exchange all X.palette X.loss] at t
  have eq : (X.marks.length:Int) = tot all (fun a => tot X.palette (f a)) := by
    rw [marks,blockLength]
    apply Fan.equalSum
    intro a _
    exact blockLength _ _
  rw [← eq,Int.one_mul,Int.one_mul] at t
  change 2*tot X.palette X.Q ≤ tot X.palette X.G+_ at t
  rw [X.qTotal] at t
  omega

def multis := paths multiTest X.cube 4
def triples (p : Path) :=
  let xs := (read all p).take 4
  xs.flatMap (fun a => xs.flatMap (fun b => xs.map (fun c => (a,b,c))))
def triMarks := X.multis.flatMap triples

theorem tripleMem {a b c e : V} {r : K} (ne : c ≠ e)
    (u : X.tri a b c r) (v : X.tri a b e r) (w : X.tri a c e r) :
    (a,b,c) ∈ X.triMarks := by
  have bc := ((X.spec _ _ _ _).mp u).1.2.2
  have be := ((X.spec _ _ _ _).mp v).1.2.2
  obtain ⟨t,mt,bt,_,ht⟩ := X.ticket ne u v
  obtain ⟨s,ms,cs,_,hs⟩ := X.ticket be (swapEdge u) w
  have eq : trace t=trace s := by
    rw [traceEq t _ ht,traceEq s _ hs]
    apply List.map_congr_left
    intro x _
    apply Bool.eq_iff_iff.mpr
    simp; grind
  have m : trace t ∈ X.multis := twoRecords X.tickets _ _ mt ms (by grind) eq 4
  have len := (traceSize t all List.length_finRange).2
  rw [X.rankTickets _ mt] at len
  refine List.mem_flatMap.mpr ⟨_,m,?_⟩
  simp only [triples,List.take_of_length_le (show (read all (trace t)).length ≤ 4 by omega)]
  exact List.mem_flatMap.mpr ⟨a,(ht a).mpr (by simp),List.mem_flatMap.mpr
    ⟨b,(ht b).mpr (by simp),List.mem_map.mpr ⟨c,(ht c).mpr (by simp),rfl⟩⟩⟩

theorem triBound : (X.triMarks.length:Int) ≤ 64*X.cube.multi := by
  have t (xs : List V) (l : xs.length ≤ 4) :
      ((xs.flatMap (fun a => xs.flatMap (fun b => xs.map (fun c => (a,b,c))))).length:Int) ≤ 64 := by
    rw [blockLength]
    apply Int.le_trans (boundedSum _ _ 16 (by
      intro a
      rw [blockLength]
      apply Int.le_trans (boundedSum _ _ 4 (by intro b; rw [List.length_map]; omega))
      omega))
    omega
  have w := (pathSizes X.cube 4).2.1
  change (X.multis.length:Int)=X.cube.multi at w
  rw [triMarks,blockLength,← w]
  apply boundedSum
  intro p
  exact t _ (by rw [List.length_take]; omega)

def keep (p : Path × Fin 2) := decide (p.1 ∈ X.cleanPaths)
def rejected (a : V) (r : K) := (X.disj a r).filter (fun t => !X.keep (orderTag a t))
def mate (a : V) (r : K) (b e : V) :=
  if h : ∃ c, c ≠ e ∧ X.tri a b c r then h.choose else b

theorem mateSpec {a b c e : V} {r : K} (ne : c ≠ e)
    (u : X.tri a b c r) (v : X.tri a b e r) : X.mate a r b e=c := by
  have h : ∃ i, i ≠ e ∧ X.tri a b i r := ⟨c,ne,u⟩
  rw [mate,dif_pos h]
  have z := X.atMostTwo _ _ _ _ _ _ h.choose_spec.2 v u
  exact (z.resolve_left h.choose_spec.1).resolve_right (Ne.symm ne)

def unpack (a : V) (r : K) (t : Edge × Edge) : List Mark :=
  [(a,t.1.1,X.mate a r t.1.1 t.1.2),(a,t.1.2,X.mate a r t.1.2 t.1.1)]
def losses (a : V) (r : K) := (X.rejected a r).flatMap (X.unpack a r)
def lost := all.flatMap (fun a => X.palette.flatMap (X.losses a))

theorem rejectMem {a b c e f : V} {r : K} (ce : c ≠ e) (bf : b ≠ f) (ef : e ≠ f)
    (u : X.tri a b c r) (v : X.tri a b e r) (w : X.tri a c f r) :
    (a,b,c) ∈ X.lost := by
  have i := ((X.spec _ _ _ _).mp u).1
  have j := ((X.spec _ _ _ _).mp v).1
  have k := ((X.spec _ _ _ _).mp w).1
  have n : [a,b,e,c,f].Nodup := by
    simp [List.nodup_cons]; unfold good at *; grind
  have sep := disjointNorm n
  have ne : norm b e ≠ norm c f := fun h => sep.1 (congrArg Prod.fst h)
  let t := (norm b e,norm c f)
  have no : pathTag a t.1 t.2 ∉ X.cleanPaths := by
    intro hp
    apply X.cleanBits _ hp
    have m (x : V) : x ∈ read all (pathTag a t.1 t.2) ↔ x ∈ [a,b,e,c,f] := by
      let g := fun y => decide (y ∈ [a,t.1.1,t.1.2,t.2.1,t.2.2])
      have z := encoded g 0 all
      change x ∈ read all (all.map g) ↔ _
      rw [← z.1,z.2.2,List.mem_filter]
      simp only [g,t,norm]
      split <;> split <;> simp [all] <;> grind
    exact ⟨a,b,c,e,r,⟨(m a).mpr (by simp),(m b).mpr (by simp),(m c).mpr (by simp)⟩,
      (m e).mpr (by simp),ce,u,v⟩
  have ht : t ∈ X.rejected a r := by
    have h : t ∈ X.disj a r := List.mem_filter.mpr
      ⟨inPairs (X.edgeMem v) (X.edgeMem w) ne,by simp [t,sep]⟩
    exact List.mem_filter.mpr ⟨h,by simp [keep,orderTag,no]⟩
  have mr := (X.paletteSpec a b c).2
  rw [((X.spec _ _ _ _).mp u).2] at mr
  refine List.mem_flatMap.mpr ⟨a,List.mem_finRange _,List.mem_flatMap.mpr
    ⟨r,mr,List.mem_flatMap.mpr ⟨t,ht,?_⟩⟩⟩
  have eq := X.mateSpec ce u v
  simp only [unpack,t,norm]
  split <;> simp [eq]

theorem alternate {a b c : V} {r : K} (_u : X.tri a b c r) (d : X.degree a r b=2) :
    ∃ e, c ≠ e ∧ X.tri a b e r := by
  obtain ⟨i,j,n,v,w⟩ := (X.two _ _ _).mp d
  by_cases h : c=i
  · exact ⟨j,h.symm ▸ n,w⟩
  · exact ⟨i,h,v⟩

theorem accounting : (X.marks.length:Int) ≤ 64*X.cube.multi+(X.lost.length:Int) := by
  have sub : X.marks ⊆ X.triMarks ++ X.lost := by
    intro z hz
    obtain ⟨a,_,m⟩ := List.mem_flatMap.mp hz
    obtain ⟨r,_,t⟩ := List.mem_flatMap.mp m
    rcases z with ⟨x,b,c⟩
    obtain ⟨eq,u,h,g⟩ := X.reqSpec t
    change x=a at eq
    subst x
    obtain ⟨e,ce,v⟩ := X.alternate u h
    obtain ⟨f,bf,w⟩ := X.alternate (swapEdge u) g
    rw [List.mem_append]
    by_cases q : e=f
    · subst f; exact Or.inl (X.tripleMem ce u v w)
    · exact Or.inr (X.rejectMem ce bf q u v w)
  have t := X.marksUnique.length_le_of_subset sub
  rw [List.length_append] at t
  have := X.triBound
  omega

theorem lossLen (a : V) (r : K) :
    (X.losses a r).length = 2*((X.pool a r).filter (fun t => !X.keep t)).length := by
  unfold losses rejected pool
  generalize X.disj a r = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : X.keep (orderTag a x) <;>
      simp [h,unpack,List.filter_map,Function.comp_def] at * <;> omega

theorem blocks {α : Type} (xs : List α) (f : α → List Mark) (g : α → List (Path × Fin 2))
    (h : ∀ i, (f i).length=2*((g i).filter (fun t => !X.keep t)).length) :
    (xs.flatMap f).length=2*((xs.flatMap g).filter (fun t => !X.keep t)).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.length_append,List.filter_append,
      List.length_append,h,ih]
    omega

theorem lostLen : X.lost.length = 2*(X.allPools.filter (fun t => !X.keep t)).length :=
  X.blocks _ _ _ (fun a => X.blocks _ _ _ (X.lossLen a))

theorem remaining (bad : X.Counter) :
    4*X.families.length + X.lost.length ≤ 2*X.allPools.length := by
  have incl : LinkSlots.slots X.cleanPaths 2 ⊆ X.allPools.filter X.keep := by
    intro z hz
    obtain ⟨p,hp,m⟩ := List.mem_flatMap.mp hz
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
    refine List.mem_filter.mpr ⟨?_,by simp [keep,hp]⟩
    obtain ⟨five,_,l⟩ := decode _ p 5 all List.length_finRange hp
    have sz : (read all p).length = 5 := by omega
    have cnt := bad _ ((sub all p).nodup (List.nodup_finRange _)) sz
    obtain ⟨a,b,c,d,e,r,u,v⟩ := X.coverage sz cnt (X.cleanBits p hp)
    have n : norm b c ≠ norm d e := fun q => (disjointNorm u.1).1 (congrArg Prod.fst q)
    rcases both n j with h|h
    · exact X.inPool l u h
    · exact X.inPool l v h
  have ndp : X.cleanPaths.Nodup := LinkSlots.distinct _ _ _
  have h := (noDup _ ndp 2).length_le_of_subset incl
  rw [slotSize] at h
  have s := filteredLen X.allPools X.keep
  rw [X.lostLen,families,List.length_map]
  omega

theorem shadowCost (S G M H : Int) (L E P W D N : Nat)
    (cv : 435897=L+E) (sh : 5*L ≤ 149*W+6*7770)
    (bound : W+H.toNat ≤ N) (cnt : (N:Int)=S)
    (cover : 4*E+D ≤ 2*P) (energy : G=34*23310+32*(2*S)-2*(P:Int))
    (charge : M ≤ 64*H+(D:Int)) :
    4568760 + 5*(G+M-4*S)+276*H ≤ 896*S := by omega

theorem revised (bad : X.Counter) :
    4568760 + 5*(tot X.palette X.G+(X.marks.length:Int)-4*X.collisionCount)
      +276*X.cube.multi ≤ 896*X.collisionCount := by
  have mm : X.families.length = X.cube.missed := by
    have h := (pathSizes X.cube.present.up 5).1
    unfold families cleanPaths Shadow37.Cube.missed
    rw [List.length_map,← h,Int.toNat_natCast]
  have cv := X.remaining bad
  rw [mm] at cv
  obtain ⟨eq,sh,bound⟩ := Shadow37.Cube.count X.cube X.layer
  have mx : X.cube.mass.toNat=X.tickets.length := by
    rw [cube,Collision37.Ticket.mass,Int.toNat_natCast]
  rw [mx] at bound
  exact shadowCost _ _ _ _ _ _ _ _ _ _ eq sh bound X.lengthTickets cv X.energyTotal X.accounting

theorem firstCut (bad : X.Counter) : 5100 ≤ X.collisionCount := by
  have := X.revised bad
  have := X.costSum
  have := (Shadow37.Cube.witnesses X.cube 4 X.layer).2.1
  omega

theorem improveNum (q m g w : Int) (q0 : 0 ≤ q) (q1 : q ≤ 36)
    (b : 2*m ≤ 36+q) (c : 36*q-q*q ≤ 2*g)
    (z : 0 ≤ w) (t : 4*q ≤ w+2*m) :
    5*(36*q+(-1)*(q*q)) ≤ 12*(g+w-2*q) := by
  by_cases h : q ≤ 12
  · have := Int.mul_nonneg q0 (show 0 ≤ 12-q by omega)
    grind
  · have := Int.mul_nonneg (show 0 ≤ q-12 by omega) (show 0 ≤ 36-q by omega)
    grind

theorem numExtra (q g z : Int) (b : 0 ≤ q ∧ q ≤ 36*((37:Nat):Int))
    (h : 5*(36*q+(-1)*z) ≤ 12*g) (m : 72*z ≤ 1260*q+q*q) :
    0 ≤ q ∧ q ≤ 1332 ∧ 5*(q*(1332-q)) ≤ 864*g := by
  rw [Int.mul_sub,Int.mul_comm q 1332]
  omega

theorem graphExtra (D : Graph37.Graph) (f g : V → Int)
    (eq : ∀ a, D.d a = f a) (lim : ∀ a, 0 ≤ f a ∧ f a ≤ 36)
    (ll : ∀ a, 5*(36*f a+(-1)*(f a*f a)) ≤ 12*g a) :
    0 ≤ tot all f ∧ tot all f ≤ 1332 ∧
    5*(tot all f*(1332-tot all f)) ≤ 864*tot all g := by
  let sq := fun a => f a*f a
  have t := mono all (fun a => 5*(36*f a + (-1)*sq a)) (fun a => 12*g a)
    (fun a _ => by have := ll a; unfold sq; omega)
  rw [scale,linearSum _ f sq,scale] at t
  have m := D.moment
  change 72*tot all (fun i => D.d i * D.d i) ≤ 1260*tot all D.d + tot all D.d*tot all D.d at m
  rw [funext eq] at m
  have b (xs : List V) : 0 ≤ tot xs f ∧ tot xs f ≤ 36*xs.length := by
    clear m t
    induction xs with
    | nil => simp [tot]
    | cons a xs ih =>
      have h := lim a
      simp only [tot,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_one] at *
      omega
  have bound := b all
  rw [show all.length=37 from List.length_finRange] at bound
  exact numExtra (tot all f) (tot all g) (tot all sq) bound t m

def excess (a : V) (r : K) := X.loss a r + ((X.requests a r).length:Int) - 2*X.q a r
def extra (r : K) := tot all (fun a => X.excess a r)
def big (r : K) : Int := if 900 ≤ X.Q r then 1 else 0

theorem curveExtra (r : K) : 0 ≤ X.Q r ∧ X.Q r ≤ 1332 ∧
    5*(X.Q r*(1332-X.Q r)) ≤ 864*X.extra r :=
  graphExtra (X.repeated r) (fun a => X.q a r) (fun a => X.excess a r)
    (fun a => X.repDegree a r) (fun a => ⟨(X.limits a r).2.1,(X.limits a r).2.2.1⟩)
    (fun a => improveNum _ _ _ _ (X.limits a r).2.1 (X.limits a r).2.2.1
      (X.limits a r).2.2.2 (X.localLoss a r) (by omega) (X.requestBound a r))

theorem pieceExtra (q g : Int) (h : 0 ≤ q ∧ q ≤ 1332 ∧ 5*(q*(1332-q)) ≤ 864*g) :
    2160*q + (-2877120)*(if 900 ≤ q then 1 else 0) ≤ 864*g ∧
    5994000*(if 900 ≤ q then 1 else 0) + (-4500)*q ≤ 864*g := by
  obtain ⟨l,u,b⟩ := h
  have pos := Int.mul_nonneg l (show 0 ≤ 1332-q by omega)
  split
  next =>
    have := Int.mul_nonneg (show 0 ≤ q-900 by omega) (show 0 ≤ 1332-q by omega)
    grind
  next =>
    have := Int.mul_nonneg l (show 0 ≤ 900-q by omega)
    grind

theorem totalExtra :
    2160*(2*X.collisionCount) + (-2877120)*tot X.palette X.big ≤ 864*tot X.palette X.extra ∧
    5994000*tot X.palette X.big + (-4500)*(2*X.collisionCount) ≤ 864*tot X.palette X.extra := by
  rw [← X.qTotal,← linearSum,← linearSum,← scale]
  exact ⟨mono _ _ _ (fun r _ => (pieceExtra _ _ (X.curveExtra r)).1),
    mono _ _ _ (fun r _ => (pieceExtra _ _ (X.curveExtra r)).2)⟩

theorem extraEq : tot X.palette X.extra =
    tot X.palette X.G + (X.marks.length:Int) - 4*X.collisionCount := by
  let f := fun a r => ((X.requests a r).length:Int)
  let j := fun r => tot all (fun a => f a r)
  have size : (X.marks.length:Int) = tot X.palette j := by
    unfold j
    rw [← exchange all X.palette f,marks,blockLength]
    apply Fan.equalSum
    intro a _
    exact blockLength _ _
  have row (r : K) : X.extra r = 1*(1*X.G r + 1*j r)+(-2)*X.Q r := by
    unfold extra G j Q
    rw [← linearSum all (fun a => X.loss a r) (fun a => f a r),← linearSum]
    apply Fan.equalSum
    intro a _
    unfold excess f
    omega
  rw [Fan.equalSum X.palette X.extra (fun r => 1*(1*X.G r + 1*j r)+(-2)*X.Q r)
    (fun r _ => row r),linearSum _ (fun r => 1*X.G r+1*j r) X.Q,linearSum _ X.G j,X.qTotal,size]
  omega

theorem finalNum (S H B T : Int) (pos : 0 ≤ H)
    (cost : 4568760 + 5*T+276*H ≤ 896*S)
    (pieces : 2160*(2*S)+(-2877120)*B ≤ 864*T ∧ 5994000*B+(-4500)*(2*S) ≤ 864*T) :
    5112 ≤ S := by
  by_cases h : B ≤ 7 <;> omega

theorem necessaryCross (bad : X.Counter) : 5112 ≤ X.collisionCount := by
  have t := X.revised bad
  rw [← X.extraEq] at t
  exact finalNum _ _ _ _ (Shadow37.Cube.witnesses X.cube 4 X.layer).2.1 t X.totalExtra

theorem rainbowCross (small : X.collisionCount ≤ 5111) :
    ∃ ys : List V, ys.Nodup ∧ ys.length=5 ∧ ¬X.witness ys := by
  apply Classical.byContradiction
  intro n
  have bad : X.Counter := by
    intro ys nd sz
    exact Classical.byContradiction (fun h => n ⟨ys,nd,sz,h⟩)
  have := X.necessaryCross bad
  omega

#print axioms firstCut
#print axioms necessaryCross
#print axioms rainbowCross
end Config
end
end Sites827
namespace Sites827
open HullLoss827 LinkSlots Plane827
noncomputable section
open Classical
set_option maxHeartbeats 2000000
namespace Config
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 0] (X : Config K)

def fourEdges (a : V) (ys : List V) (es : List Edge) :=
  es.length = 4 ∧ ∃ r, ∀ b ∈ ys, ∃ i j, i ≠ j ∧ i ∈ ys ∧ j ∈ ys ∧
    X.tri a b i r ∧ X.tri a b j r ∧ norm b i ∈ es ∧ norm b j ∈ es
def chosen (a : V) (ys : List V) :=
  if h : ∃ es, X.fourEdges a ys es then h.choose else []

omit [IsCharP K 0] in
theorem chosenSize (a : V) (ys : List V) : (X.chosen a ys).length ≤ 4 := by
  unfold chosen
  split
  next h => exact Nat.le_of_eq h.choose_spec.1
  next => simp

theorem inChosen {a b c e f : V} {r : K} {ys : List V}
    (nd : [a,b,e,f,c].Nodup) (set : ∀ i, i ∈ ys ↔ i ∈ [b,e,f,c])
    (u : X.tri a b e r) (v : X.tri a e f r) (w : X.tri a f c r) (z : X.tri a c b r) :
    norm b e ∈ X.chosen a ys := by
  have n := nd
  simp [List.nodup_cons] at n
  have h : ∃ es, X.fourEdges a ys es := by
    refine ⟨[norm b e,norm e f,norm f c,norm c b],rfl,r,?_⟩
    intro x hx
    rw [set] at hx
    simp at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact ⟨e,c,by grind,(set _).mpr (by simp),(set _).mpr (by simp),u,swapEdge z,by simp,
        by rw [normSwap x c]; simp⟩
    · exact ⟨f,b,by grind,(set _).mpr (by simp),(set _).mpr (by simp),v,swapEdge u,by simp,
        by rw [normSwap x b]; simp⟩
    · exact ⟨c,e,by grind,(set _).mpr (by simp),(set _).mpr (by simp),w,swapEdge v,by simp,
        by rw [normSwap x e]; simp⟩
    · exact ⟨b,f,by grind,(set _).mpr (by simp),(set _).mpr (by simp),z,swapEdge w,by simp,
        by rw [normSwap x f]; simp⟩
  rw [chosen,dif_pos h]
  obtain ⟨s,t⟩ := h.choose_spec.2
  obtain ⟨i,j,ne,hi,hj,ti,tj,mi,mj⟩ := t b ((set b).mpr (by simp))
  have bi := ((X.spec _ _ _ _).mp ti).1.2.2
  have bj := ((X.spec _ _ _ _).mp tj).1.2.2
  by_cases hit : e=i ∨ e=j
  · rcases hit with rfl|rfl <;> assumption
  rw [set] at hi hj
  simp at hi hj
  have eq : c=i ∨ c=j := by grind
  have tc : X.tri a b c s := by rcases eq with rfl|rfl <;> assumption
  have rs := ((X.spec _ _ _ _).mp tc).2.symm.trans ((X.spec _ _ _ _).mp (swapEdge z)).2
  subst s
  have := X.atMostTwo _ _ _ _ _ _ u ti tj
  grind

def recover (a : V) (p : Edge) : Mark :=
  (a,p.2,X.mate a (X.rad a p.2 p.1) p.2 p.1)
def squareListAt (p : Path) :=
  let ys := read all p
  ((all.filter (fun i => !decide (i ∈ ys))).take 33).flatMap (fun a =>
    (X.chosen a ys).map (X.recover a))
def sqMarks := X.multis.flatMap X.squareListAt

theorem sqBound : (X.sqMarks.length:Int) ≤ 132*X.cube.multi := by
  have w := (pathSizes X.cube 4).2.1
  change (X.multis.length:Int)=X.cube.multi at w
  rw [sqMarks,blockLength,← w]
  apply boundedSum
  intro p
  unfold squareListAt
  dsimp only
  rw [blockLength]
  apply Int.le_trans (boundedSum _ _ 4 (by
    intro a; rw [List.length_map]; exact Int.ofNat_le.mpr (X.chosenSize a _)))
  rw [List.length_take]
  omega

theorem squareMem {a b c e f : V} {r : K} (lt : e<b)
    (n : [a,b,e,c,f].Nodup) (u : X.tri a b c r) (v : X.tri a b e r)
    (w : X.tri a c f r) (g : X.tri a e f r) :
    (a,b,c) ∈ X.sqMarks := by
  let l := [b,e,f,c]
  let test := fun i => decide (i ∈ l)
  let p := all.map test
  have nd : [a,b,e,f,c].Nodup := by simp [List.nodup_cons] at n ⊢; grind
  have sq : X.Cycle p := ⟨a,b,e,f,c,r,nd,v,g,swapEdge w,swapEdge u,rfl⟩
  obtain ⟨t,mt,s,ms,ne,ht,hs⟩ := X.squareTickets p sq
  have mp : p ∈ X.multis := ht ▸ twoRecords X.tickets _ _ mt ms ne (ht.trans hs.symm) 4
  have eq : read all p = all.filter test := by
    have z := encoded test 0 all
    unfold p; rw [← z.1,z.2.2]
  have set (i : V) : i ∈ read all p ↔ i ∈ [b,e,f,c] := by
    rw [eq,List.mem_filter]; simp [all,test,l]
  have size := (traceSize t all List.length_finRange).2
  rw [X.rankTickets _ mt,ht,eq] at size
  have bnd := filteredLen all test
  rw [show all.length=37 from List.length_finRange] at bnd
  have same : (fun i => !decide (i ∈ read all p)) = (fun i => !test i) := by
    funext i; simp [set,test,l]
  have inc := X.inChosen nd set v g (swapEdge w) (swapEdge u)
  have recov : X.recover a (norm b e)=(a,b,c) := by
    have ce : c ≠ e := by simp [List.nodup_cons] at nd; grind
    simp [recover,norm,Fin.not_lt.mpr (Fin.le_of_lt lt),((X.spec _ _ _ _).mp v).2,X.mateSpec ce u v]
  refine List.mem_flatMap.mpr ⟨p,mp,?_⟩
  unfold squareListAt
  dsimp only
  have short : (all.filter (fun i => !test i)).length ≤ 33 := (show ∀ x y : Nat, (x:Int)=4 → x+y=37 → y≤33 from by intros; omega) _ _ size bnd
  rw [same,List.take_of_length_le short]
  exact List.mem_flatMap.mpr ⟨a,List.mem_filter.mpr ⟨List.mem_finRange _,
    by simp [test,l,List.nodup_cons] at nd ⊢; grind⟩,List.mem_map.mpr ⟨_,inc,recov⟩⟩

def select (a : V) (r : K) (t : Edge × Edge) : Mark :=
  if X.tri a t.1.1 t.2.1 r ∨ X.tri a t.1.1 t.2.2 r then
    (a,t.1.1,X.mate a r t.1.1 t.1.2)
  else (a,t.1.2,X.mate a r t.1.2 t.1.1)

def picked (a : V) (r : K) := (X.rejected a r).map (X.select a r)
def used := all.flatMap (fun a => X.palette.flatMap (X.picked a))

theorem usedLen : X.lost.length = 2*X.used.length := by
  have u (a : V) (r : K) : (X.losses a r).length = 2*(X.picked a r).length := by
    unfold losses picked
    rw [List.length_map]
    generalize X.rejected a r = xs
    induction xs <;> simp [unpack] at * <;> omega
  have double {α : Type} (xs : List α) (f g : α → List Mark)
      (h : ∀ i, (f i).length=2*(g i).length) :
      (xs.flatMap f).length=2*(xs.flatMap g).length := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      rw [List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append,h,ih]
      omega
  exact double _ _ _ (fun a => double _ _ _ (u a))
theorem chooseMark {a b c e f : V} {r : K} (ce : c ≠ e) (bf : b ≠ f) (ef : e ≠ f)
    (u : X.tri a b c r) (v : X.tri a b e r) (w : X.tri a c f r) :
    (a,b,c) ∈ X.sqMarks ++ X.used := by
  have i := ((X.spec _ _ _ _).mp u).1
  have j := ((X.spec _ _ _ _).mp v).1
  have k := ((X.spec _ _ _ _).mp w).1
  have n : [a,b,e,c,f].Nodup := by
    simp [List.nodup_cons]; unfold good at *; grind
  have sep := disjointNorm n
  have ne : norm b e ≠ norm c f := fun h => sep.1 (congrArg Prod.fst h)
  let t := (norm b e,norm c f)
  have no : pathTag a t.1 t.2 ∉ X.cleanPaths := by
    intro hp
    apply X.cleanBits _ hp
    have m (x : V) : x ∈ read all (pathTag a t.1 t.2) ↔ x ∈ [a,b,e,c,f] := by
      let g := fun y => decide (y ∈ [a,t.1.1,t.1.2,t.2.1,t.2.2])
      have z := encoded g 0 all
      change x ∈ read all (all.map g) ↔ _
      rw [← z.1,z.2.2,List.mem_filter]
      simp only [g,t,norm]
      split <;> split <;> simp [all] <;> grind
    exact ⟨a,b,c,e,r,⟨(m a).mpr (by simp),(m b).mpr (by simp),(m c).mpr (by simp)⟩,
      (m e).mpr (by simp),ce,u,v⟩
  have ht : t ∈ X.rejected a r := by
    have h : t ∈ X.disj a r := List.mem_filter.mpr
      ⟨inPairs (X.edgeMem v) (X.edgeMem w) ne,by simp [t,sep]⟩
    exact List.mem_filter.mpr ⟨h,by simp [keep,orderTag,no]⟩
  have mr := (X.paletteSpec a b c).2
  rw [((X.spec _ _ _ _).mp u).2] at mr
  rw [List.mem_append]
  by_cases hh : e<b ∧ X.tri a e f r
  · exact Or.inl (X.squareMem hh.1 n u v w hh.2)
  right
  refine List.mem_flatMap.mpr ⟨a,List.mem_finRange _,List.mem_flatMap.mpr
    ⟨r,mr,List.mem_map.mpr ⟨t,ht,?_⟩⟩⟩
  have eq := X.mateSpec ce u v
  have nc : ¬ X.tri a e c r := by
    intro h
    have := X.atMostTwo _ _ _ _ _ _ (swapEdge h) (swapEdge u) w
    grind
  have be := j.2.2
  simp only [select,t,norm]
  split <;> split <;> simp only <;> split <;> grind
open TripleCharge (three threeRecords surplus)
def crowded := paths three X.cube 4
def manyMarks := X.crowded.flatMap triples

theorem crowdedMem {a b c e : V} {r : K} (ne : c ≠ e)
    (u : X.tri a b c r) (v : X.tri a b e r) (w : X.tri a c e r) :
    (a,b,c) ∈ X.manyMarks := by
  have bc := ((X.spec _ _ _ _).mp u).1.2.2
  have be := ((X.spec _ _ _ _).mp v).1.2.2
  obtain ⟨t,mt,bt,_,ht⟩ := X.ticket ne u v
  obtain ⟨s,ms,cs,_,hs⟩ := X.ticket be (swapEdge u) w
  have eq : trace t=trace s := by
    rw [traceEq t _ ht,traceEq s _ hs]
    apply List.map_congr_left
    intro x _
    apply Bool.eq_iff_iff.mpr
    simp; grind
  obtain ⟨d,md,ed,_,hd⟩ := X.ticket bc (swapEdge v) (swapEdge w)
  have eqd : trace t=trace d := by
    rw [traceEq t _ ht,traceEq d _ hd]
    apply List.map_congr_left
    intro x _
    apply Bool.eq_iff_iff.mpr
    simp; grind
  have m : trace t ∈ X.crowded := threeRecords X.tickets _ _ _ mt ms md
    (by grind) (by grind) (by grind) eq eqd 4
  have len := (traceSize t all List.length_finRange).2
  rw [X.rankTickets _ mt] at len
  refine List.mem_flatMap.mpr ⟨_,m,?_⟩
  simp only [triples,List.take_of_length_le (show (read all (trace t)).length ≤ 4 by omega)]
  exact List.mem_flatMap.mpr ⟨a,(ht a).mpr (by simp),List.mem_flatMap.mpr
    ⟨b,(ht b).mpr (by simp),List.mem_map.mpr ⟨c,(ht c).mpr (by simp),rfl⟩⟩⟩

theorem manyBound : (X.manyMarks.length:Int) ≤ 64*(X.crowded.length:Int) := by
  have t (xs : List V) (l : xs.length ≤ 4) :
      ((xs.flatMap (fun a => xs.flatMap (fun b => xs.map (fun c => (a,b,c))))).length:Int) ≤ 64 := by
    rw [blockLength]
    apply Int.le_trans (boundedSum _ _ 16 (by
      intro a
      rw [blockLength]
      apply Int.le_trans (boundedSum _ _ 4 (by intro b; rw [List.length_map]; omega))
      omega))
    omega
  rw [manyMarks,blockLength]
  apply boundedSum
  intro p
  exact t _ (by rw [List.length_take]; omega)

theorem secondCount : (X.marks.length:Int) ≤ 64*(X.crowded.length:Int)+132*X.cube.multi+(X.used.length:Int) := by
  have sub : X.marks ⊆ X.manyMarks ++ (X.sqMarks ++ X.used) := by
    intro z hz
    obtain ⟨a,_,m⟩ := List.mem_flatMap.mp hz
    obtain ⟨r,_,t⟩ := List.mem_flatMap.mp m
    rcases z with ⟨x,b,c⟩
    obtain ⟨eq,u,h,g⟩ := X.reqSpec t
    change x=a at eq
    subst x
    obtain ⟨e,ce,v⟩ := X.alternate u h
    obtain ⟨f,bf,w⟩ := X.alternate (swapEdge u) g
    rw [List.mem_append]
    by_cases q : e=f
    · subst f; exact Or.inl (X.crowdedMem ce u v w)
    · exact Or.inr (X.chooseMark ce bf q u v w)
  have t := X.marksUnique.length_le_of_subset sub
  rw [List.length_append,List.length_append] at t
  have := X.manyBound
  have := X.sqBound
  omega

theorem firstCount : (X.marks.length:Int) ≤ 64*(X.crowded.length:Int)+(X.lost.length:Int) := by
  have sub : X.marks ⊆ X.manyMarks ++ X.lost := by
    intro z hz
    obtain ⟨a,_,m⟩ := List.mem_flatMap.mp hz
    obtain ⟨r,_,t⟩ := List.mem_flatMap.mp m
    rcases z with ⟨x,b,c⟩
    obtain ⟨eq,u,h,g⟩ := X.reqSpec t
    change x=a at eq
    subst x
    obtain ⟨e,ce,v⟩ := X.alternate u h
    obtain ⟨f,bf,w⟩ := X.alternate (swapEdge u) g
    rw [List.mem_append]
    by_cases q : e=f
    · subst f; exact Or.inl (X.crowdedMem ce u v w)
    · exact Or.inr (X.rejectMem ce bf q u v w)
  have t := X.marksUnique.length_le_of_subset sub
  rw [List.length_append] at t
  have := X.manyBound
  omega

theorem priceNum (q m g w : Int) (q0 : 0 ≤ q) (q1 : q ≤ 36)
    (b : 2*m ≤ 36+q) (c : 36*q-q*q ≤ 2*g)
    (z : 0 ≤ w) (t : 4*q ≤ w+2*m) :
    12*q ≤ g+6*w := by
  by_cases h : q ≤ 12
  · have := Int.mul_nonneg q0 (show 0 ≤ 12-q by omega)
    grind
  · have := Int.mul_nonneg (show 0 ≤ q-12 by omega) (show 0 ≤ 36-q by omega)
    grind

theorem price : 24*X.collisionCount ≤ tot X.palette X.G + 6*(X.marks.length:Int) := by
  let f := fun a r => ((X.requests a r).length:Int)
  have s (a : V) : 12*tot X.palette (X.q a) ≤ 1*tot X.palette (X.loss a)+6*tot X.palette (f a) := by
    rw [← scale,← linearSum]
    apply mono
    intro r _
    rw [Int.one_mul]
    exact priceNum _ _ _ _ (X.limits a r).2.1 (X.limits a r).2.2.1
      (X.limits a r).2.2.2 (X.localLoss a r) (by unfold f; omega) (X.requestBound a r)
  have t := mono all (fun a => 12*tot X.palette (X.q a))
    (fun a => 1*tot X.palette (X.loss a)+6*tot X.palette (f a)) (fun a _ => s a)
  rw [scale,linearSum _ (fun a => tot X.palette (X.loss a)) (fun a => tot X.palette (f a)),
    exchange all X.palette X.q,exchange all X.palette X.loss] at t
  have eq : (X.marks.length:Int) = tot all (fun a => tot X.palette (f a)) := by
    rw [marks,blockLength]
    apply Fan.equalSum
    intro a _
    exact blockLength _ _
  rw [← eq,Int.one_mul] at t
  change 12*tot X.palette X.Q ≤ tot X.palette X.G+_ at t
  rw [X.qTotal] at t
  omega

theorem dualNum (S G M H T : Int) (L E P W D N U J : Nat)
    (cv : 435897=L+E) (sh : 5*L ≤ 149*W+6*7770)
    (bound : W+H.toNat+J ≤ N) (cnt : (N:Int)=S)
    (cover : 4*E+D ≤ 2*P) (energy : G=34*23310+32*(2*S)-2*(P:Int))
    (first : M ≤ 64*(J:Int)+(D:Int)) (second : M ≤ 64*(J:Int)+132*H+(U:Int))
    (du : D=2*U) (price : 24*S ≤ G+6*M) (eq : T=G+M-4*S) :
    4568760+5*T+596*H+276*(J:Int) ≤ 896*S ∧
    4568760+4*T ≤ 876*S+724*H+44*(J:Int) := by omega

theorem dual (bad : X.Counter) :
    4568760+5*tot X.palette X.extra+596*X.cube.multi+276*(X.crowded.length:Int) ≤ 896*X.collisionCount ∧
    4568760+4*tot X.palette X.extra ≤ 876*X.collisionCount+724*X.cube.multi+44*(X.crowded.length:Int) := by
  have mm : X.families.length = X.cube.missed := by
    have h := (pathSizes X.cube.present.up 5).1
    unfold families cleanPaths Shadow37.Cube.missed
    rw [List.length_map,← h,Int.toNat_natCast]
  have cv := X.remaining bad
  rw [mm] at cv
  obtain ⟨eq,sh,_⟩ := Shadow37.Cube.count X.cube X.layer
  have mx : X.cube.mass.toNat=X.tickets.length := by
    rw [cube,Collision37.Ticket.mass,Int.toNat_natCast]
  have extra := surplus X.cube 4 X.layer
  have w := Shadow37.Cube.witnesses X.cube 4 X.layer
  have nn := (Shadow37.Cube.indicator _ 4 w.1).2
  have bound := TripleCharge.auxMass _ _ _ _ nn w.2.1 extra
  rw [mx] at bound
  exact dualNum _ _ _ _ _ _ _ _ _ _ _ _ _ eq sh bound X.lengthTickets cv X.energyTotal
    X.firstCount X.secondCount X.usedLen X.price X.extraEq
def large (r : K) : Int := if 998 ≤ X.Q r then 1 else 0
theorem pieceTight (q g : Int) (h : 0 ≤ q ∧ q ≤ 1332 ∧ 5*(q*(1332-q)) ≤ 864*g) :
    1670*q + (-2224440)*(if 998 ≤ q then 1 else 0) ≤ 864*g ∧
    6646680*(if 998 ≤ q then 1 else 0) + (-4990)*q ≤ 864*g := by
  obtain ⟨l,u,b⟩ := h
  have pos := Int.mul_nonneg l (show 0 ≤ 1332-q by omega)
  split
  next =>
    have := Int.mul_nonneg (show 0 ≤ q-998 by omega) (show 0 ≤ 1332-q by omega)
    grind
  next =>
    have := Int.mul_nonneg l (show 0 ≤ 998-q by omega)
    grind

theorem totalTight :
    1670*(2*X.collisionCount) + (-2224440)*tot X.palette X.large ≤ 864*tot X.palette X.extra ∧
    6646680*tot X.palette X.large + (-4990)*(2*X.collisionCount) ≤ 864*tot X.palette X.extra := by
  rw [← X.qTotal,← linearSum,← linearSum,← scale]
  exact ⟨mono _ _ _ (fun r _ => (pieceTight _ _ (X.curveExtra r)).1),
    mono _ _ _ (fun r _ => (pieceTight _ _ (X.curveExtra r)).2)⟩

theorem tightNum (S H B T : Int) (J : Nat)
    (cost : 4568760+5*T+596*H+276*(J:Int) ≤ 896*S ∧
      4568760+4*T ≤ 876*S+724*H+44*(J:Int))
    (pieces : 1670*(2*S)+(-2224440)*B ≤ 864*T ∧ 6646680*B+(-4990)*(2*S) ≤ 864*T) :
    5162 ≤ S := by
  by_cases h : B ≤ 7 <;> by_cases k : H ≤ 76 <;> omega

theorem necessarySquare (bad : X.Counter) : 5162 ≤ X.collisionCount :=
  tightNum _ _ _ _ _ (X.dual bad) X.totalTight

theorem rainbowSquare (small : X.collisionCount ≤ 5161) :
    ∃ ys : List V, ys.Nodup ∧ ys.length=5 ∧ ¬X.witness ys := by
  apply Classical.byContradiction
  intro n
  have bad : X.Counter := by
    intro ys nd sz
    exact Classical.byContradiction (fun h => n ⟨ys,nd,sz,h⟩)
  have := X.necessarySquare bad
  omega

theorem densityNum (S H T : Int) (J : Nat)
    (cost : 4568760+5*T+596*H+276*(J:Int) ≤ 896*S ∧
      4568760+4*T ≤ 876*S+724*H+44*(J:Int)) (s : S ≤ 5162) :
    T ≤ 2100 := by
  by_cases k : H ≤ 76 <;> omega

theorem residualNum (q m p w : Int) (qm : q ≤ m) (q0 : 0 ≤ q) (q1 : q ≤ 36)
    (b : 2*m ≤ 36+q) (c : p+2*q ≤ m*(m-1))
    (z : 0 ≤ w) (t : 4*q ≤ w+2*m) :
    0 ≤ 34*m+32*q-2*p+w-2*q ∧
    (0 < q → q < 36 → 30 ≤ 34*m+32*q-2*p+w-2*q) := by
  have base := costNum q m p w qm q0 q1 b c z t
  refine ⟨by omega,?_⟩
  intro l h
  have hi : m ≤ 35 := by omega
  by_cases sm : m ≤ 17
  · have := Int.mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ 17-m by omega)
    grind
  have g : 0 ≤ (m-18)*(35-m) := Int.mul_nonneg (by omega) (by omega)
  by_cases e : m=18
  · subst m; omega
  by_cases e : m=35
  · subst m; omega
  have g' := Int.mul_nonneg (show 0 ≤ m-19 by omega) (show 0 ≤ 34-m by omega)
  by_cases e : m=19
  · subst m; omega
  have g2 := Int.mul_nonneg (show 0 ≤ m-20 by omega) (show 0 ≤ 34-m by omega)
  grind

theorem residue (a : V) (r : K) :
    0 ≤ X.excess a r ∧ (0 < X.q a r → X.q a r < 36 → 30 ≤ X.excess a r) := by
  obtain ⟨_,q0,q1,b⟩ := X.limits a r
  have w := (bin (ns a) (X.degree a r) (fun i _ => X.cap a i r)).1
  have h := X.handshake a r
  have qm : X.q a r ≤ X.m a r := by unfold q; unfold num at *; omega
  exact residualNum _ _ _ _ qm q0 q1 b (X.poolBound a r) (by omega) (X.requestBound a r)

theorem density (a : V) (r : K) :
    15*X.q a r ≤ 16*X.excess a r + 540*X.fullFlag a r := by
  obtain ⟨_,q0,q1,b⟩ := X.limits a r
  obtain ⟨pos,high⟩ := X.residue a r
  have t := X.requestBound a r
  have c := X.poolBound a r
  have w := (bin (ns a) (X.degree a r) (fun i _ => X.cap a i r)).1
  have h := X.handshake a r
  have qm : X.q a r ≤ X.m a r := by unfold q; unfold num at *; omega
  unfold fullFlag
  split
  · omega
  by_cases sm : X.q a r ≤ 32
  · omega
  have eq : X.m a r = 33 ∨ X.m a r = 34 ∨ X.m a r = 35 := by omega
  unfold excess loss
  rcases eq with e|e|e <;> rw [e] at c <;> omega

def fullAt (r : K) := tot all (fun a => X.fullFlag a r)

theorem fullSum : tot X.palette X.fullAt = X.fullCount :=
  (exchange all X.palette X.fullFlag).symm

theorem endData (bad : X.Counter) (small : X.collisionCount ≤ 5162) :
    tot X.palette X.extra ≤ 2100 ∧ 225 ≤ X.fullCount := by
  have b := densityNum _ _ _ _ (X.dual bad) small
  have step (r : K) : 15*X.Q r ≤ 16*X.extra r+540*X.fullAt r := by
    unfold Q extra fullAt
    rw [← scale,← linearSum]
    exact mono _ _ _ (fun a _ => X.density a r)
  have t := mono X.palette (fun r => 15*X.Q r) (fun r => 16*X.extra r+540*X.fullAt r)
    (fun r _ => step r)
  rw [scale,linearSum _ X.extra X.fullAt,X.fullSum,X.qTotal] at t
  have n := X.necessarySquare bad
  exact ⟨b,by omega⟩

theorem seven (bad : X.Counter) (small : X.collisionCount ≤ 5162) :
    ∃ a, 7 ≤ (X.radiiAt a).length := by
  have h := (X.endData bad small).2
  apply Classical.byContradiction
  intro n
  have u := boundedSum all (fun a => tot X.palette (X.fullFlag a)) 6 (by
    intro a
    have eq : ((X.radiiAt a).length:Int) = tot X.palette (X.fullFlag a) :=
      flagSize X.palette (X.q a)
    apply Int.le_of_not_gt; intro hi; exact n ⟨a,by omega⟩)
  rw [show all.length=37 from List.length_finRange] at u
  change X.fullCount ≤ 6*((37:Nat):Int) at u
  omega

theorem reaches {a : V} {r : K} (h : X.q a r=36) (b : V) : 0 < X.q b r := by
  by_cases e : b=a
  · rw [e,h]; decide
  have aux (xs : List V) (P : V → Prop) :
      num xs P = (xs.length:Int) → ∀ i ∈ xs, P i := by
    intro h
    have eq : (xs.filter (testP P)).length = xs.length := Int.ofNat_inj.mp h
    have incl := List.filter_sublist (p:=testP P) (l:=xs)
    have same := incl.eq_of_length eq
    intro i hi
    rw [← same] at hi
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  have d := aux (ns a) (fun i => X.degree a r i=2)
    (by rw [len]; exact h) b ((mem a b).mpr e)
  rw [X.chordSym] at d
  have ha : a ∈ (ns b).filter (testP (fun i => X.degree b r i=2)) :=
    List.mem_filter.mpr ⟨(mem b a).mpr (Ne.symm e),by simp [testP,d]⟩
  exact Int.ofNat_lt.mpr (List.length_pos_of_mem ha)

theorem shared (bad : X.Counter) (small : X.collisionCount ≤ 5162) :
    ∃ r ∈ X.palette, 29 ≤ X.fullAt r := by
  obtain ⟨b,h⟩ := X.endData bad small
  apply Classical.byContradiction
  intro no
  have step (r : K) (hr : r ∈ X.palette) : 270*X.fullAt r ≤ 28*X.extra r := by
    have lim : X.fullAt r ≤ 28 := by
      apply Int.le_of_not_gt; intro hi; exact no ⟨r,hr,by omega⟩
    by_cases ex : ∃ a, X.q a r=36
    · obtain ⟨a,ha⟩ := ex
      have u := boundedSum all (fun i => (-1)*X.excess i r+(-30)*X.fullFlag i r) (-30) (by
        intro i
        obtain ⟨p,q⟩ := X.residue i r
        have := X.reaches ha i
        have := (X.limits i r).2.2.1
        unfold fullFlag
        split <;> omega)
      rw [linearSum _ (fun i => X.excess i r) (fun i => X.fullFlag i r),
        show all.length=37 from List.length_finRange] at u
      change (-1)*X.extra r + (-30)*X.fullAt r ≤ (-30)*((37:Nat):Int) at u
      omega
    · unfold fullAt extra
      rw [← scale,← scale]
      apply mono
      intro a _
      have := (X.residue a r).1
      have n : X.q a r ≠ 36 := fun e => ex ⟨a,e⟩
      rw [fullFlag,if_neg n]
      omega
  have u := mono X.palette (fun r => 270*X.fullAt r) (fun r => 28*X.extra r) step
  rw [scale,scale,X.fullSum] at u
  omega

#print axioms dual
#print axioms necessarySquare
#print axioms rainbowSquare
#print axioms endData
#print axioms seven
#print axioms shared
end Config
end
end Sites827
namespace Sites827
open HullLoss827 LinkSlots Plane827
noncomputable section
open Classical
set_option maxHeartbeats 3000000
namespace Config
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 0] (X : Config K)

def delta (m : Int) := m-18*((m+9)/18)
def gap (m : Int) := max (delta m) (-delta m)

theorem localNum (m q p w : Int) (qm : q ≤ m) (q0 : 0 ≤ q) (q1 : q ≤ 36)
    (b : 2*m ≤ 36+q) (c : p+2*q ≤ m*(m-1))
    (z : 0 ≤ w) (t : 4*q ≤ w+2*m) :
    16*gap m ≤ 34*m+32*q-2*p+w-2*q ∧
    2*(36*q-q*q) ≤ 3*(34*m+32*q-2*p+w-2*q + 16*gap m) := by
  have sq : 0 ≤ q*q := Int.mul_nonneg q0 q0
  by_cases h : m ≤ 18
  · have u := Int.mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ 18-m by omega)
    have v : 0 ≤ gap m := by unfold gap; omega
    constructor
    · by_cases s : m ≤ 9
      · have d : gap m = m := by unfold gap delta; omega
        have := Int.mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ 9-m by omega)
        grind
      · have d : gap m = 18-m := by unfold gap delta; omega
        have := Int.mul_nonneg (show 0 ≤ m-9 by omega) (show 0 ≤ 18-m by omega)
        grind
    · grind
  have u := Int.mul_nonneg (show 0 ≤ q-2*m+36 by omega) (show 0 ≤ q+2*m-36 by omega)
  by_cases s : m ≤ 27
  · have d : gap m = m-18 := by unfold gap delta; omega
    have := Int.mul_nonneg (show 0 ≤ m-18 by omega) (show 0 ≤ 27-m by omega)
    have := Int.mul_nonneg (show 0 ≤ m-19 by omega) (show 0 ≤ m-18 by omega)
    constructor
    · by_cases s2 : m ≤ 24
      · have := Int.mul_nonneg (show 0 ≤ m-18 by omega) (show 0 ≤ 24-m by omega)
        grind
      · have := Int.mul_nonneg (show 0 ≤ m-24 by omega) (show 0 ≤ 27-m by omega)
        grind
    · grind
  · have d : gap m = 36-m := by unfold gap delta; omega
    have := Int.mul_nonneg (show 0 ≤ m-27 by omega) (show 0 ≤ 36-m by omega)
    have := Int.mul_nonneg (show 0 ≤ 36-m by omega) (show 0 ≤ 36-m by omega)
    constructor <;> grind

theorem penalty (a : V) (r : K) :
    16*gap (X.m a r) ≤ X.excess a r ∧
    2*(36*X.q a r-X.q a r*X.q a r) ≤ 3*(X.excess a r+16*gap (X.m a r)) := by
  obtain ⟨_,q0,q1,b⟩ := X.limits a r
  have w := (bin (ns a) (X.degree a r) (fun i _ => X.cap a i r)).1
  have h := X.handshake a r
  have qm : X.q a r ≤ X.m a r := by unfold q; unfold num at *; omega
  exact localNum _ _ _ _ qm q0 q1 b (X.poolBound a r) (by omega) (X.requestBound a r)

theorem addGap (x y : Int) : gap (x+y) ≤ gap x + gap y := by
  unfold gap delta
  omega

theorem flipGap (x : Int) : gap (630-x) = gap x := by
  unfold gap delta
  omega

theorem pay {α : Type} (xs : List α) (m g : α → Int) (h : ∀ i, 16*gap (m i) ≤ g i) :
    16*gap (tot xs m) ≤ tot xs g := by
  induction xs with
  | nil => change (16:Int)*gap 0 ≤ 0; decide
  | cons i xs ih =>
    have u := addGap (m i) (tot xs m)
    have v := h i
    simp only [tot,List.map_cons,List.sum_cons] at *
    omega

theorem payOther {α : Type} (xs : List α) (m g : α → Int) (h : ∀ i, 16*gap (m i) ≤ g i)
    (r : α) (hr : r ∈ xs) (s : tot xs m = 630) :
    g r + 16*gap (m r) ≤ tot xs g := by
  have splitSum (f : α → Int) : tot xs f = f r + tot (xs.erase r) f := by
    have eq := List.perm_cons_erase hr
    rw [permSum _ _ f eq]
    simp [tot]
  have z := pay (xs.erase r) m g h
  have e : tot (xs.erase r) m = 630-m r := by have := splitSum m; omega
  rw [e,flipGap] at z
  rw [splitSum g]
  omega

def apexCost (a : V) := tot X.palette (X.excess a)
def T := tot X.palette X.extra
theorem tEq : tot all X.apexCost = X.T := exchange _ _ X.excess

theorem apexCurve (r : K) (hr : r ∈ X.palette) (a : V) :
    2*(36*X.q a r-X.q a r*X.q a r) ≤ 3*X.apexCost a := by
  have h := payOther X.palette (X.m a) (X.excess a) (fun i => (X.penalty a i).1) r hr (X.totalM a)
  have := (X.penalty a r).2
  unfold apexCost
  omega
theorem numBudget (q g z : Int) (b : 0 ≤ q ∧ q ≤ 36*((37:Nat):Int))
    (h : 2*(36*q+(-1)*z) ≤ 3*g) (m : 72*z ≤ 1260*q+q*q) :
    0 ≤ q ∧ q ≤ 1332 ∧ 2*(q*(1332-q)) ≤ 216*g := by
  rw [Int.mul_sub,Int.mul_comm q 1332]
  omega

theorem graphBudget (D : Graph37.Graph) (f g : V → Int)
    (eq : ∀ a, D.d a = f a) (lim : ∀ a, 0 ≤ f a ∧ f a ≤ 36)
    (ll : ∀ a, 2*(36*f a+(-1)*(f a*f a)) ≤ 3*g a) :
    0 ≤ tot all f ∧ tot all f ≤ 1332 ∧
    2*(tot all f*(1332-tot all f)) ≤ 216*tot all g := by
  let sq := fun a => f a*f a
  have t := mono all (fun a => 2*(36*f a + (-1)*sq a)) (fun a => 3*g a)
    (fun a _ => by have := ll a; unfold sq; omega)
  rw [scale,linearSum _ f sq,scale] at t
  have m := D.moment
  change 72*tot all (fun i => D.d i * D.d i) ≤ 1260*tot all D.d + tot all D.d*tot all D.d at m
  rw [funext eq] at m
  have b (xs : List V) : 0 ≤ tot xs f ∧ tot xs f ≤ 36*xs.length := by
    clear m t
    induction xs with
    | nil => simp [tot]
    | cons a xs ih =>
      have h := lim a
      simp only [tot,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_one] at *
      omega
  have bound := b all
  rw [show all.length=37 from List.length_finRange] at bound
  exact numBudget (tot all f) (tot all g) (tot all sq) bound t m

theorem radiusBudget (r : K) (hr : r ∈ X.palette) :
    X.Q r*(1332-X.Q r) ≤ 108*X.T := by
  have b := graphBudget (X.repeated r) (fun a => X.q a r) X.apexCost
    (fun a => X.repDegree a r) (fun a => ⟨(X.limits a r).2.1,(X.limits a r).2.2.1⟩)
    (fun a => by have := X.apexCurve r hr a; omega)
  rw [X.tEq] at b
  change _ ∧ _ ∧ 2*(X.Q r*(1332-X.Q r)) ≤ 216*X.T at b
  omega

theorem gapNum (q t : Int) (h : q*(1332-q) ≤ 108*t) (u : t ≤ 2100) :
    q ≤ 200 ∨ 1132 ≤ q := by
  by_cases a : q ≤ 200
  · exact Or.inl a
  by_cases b : 1132 ≤ q
  · exact Or.inr b
  have := Int.mul_nonneg (show 0 ≤ q-201 by omega) (show 0 ≤ 1131-q by omega)
  grind

theorem pairPrice (q g k : Int) (l : 0 ≤ q) (u : q ≤ 1332)
    (c : 5*(q*(1332-q)) ≤ 864*g)
    (hk : 997 < k) (s : q ≤ 1332-k ∨ k ≤ q) :
    5*k*q + (-(5*k*1332))*(if 998 ≤ q then 1 else 0) ≤ 864*g ∧
    5*k*1332*(if 998 ≤ q then 1 else 0) + (-(5*k))*q ≤ 864*g := by
  have p := Int.mul_nonneg l (show 0 ≤ 1332-q by omega)
  have f := Int.mul_nonneg (show 0 ≤ k by omega) l
  have z := Int.mul_nonneg (show 0 ≤ k by omega) (show 0 ≤ 1332-q by omega)
  rcases s with h|h
  · have := Int.mul_nonneg l (show 0 ≤ 1332-q-k by omega)
    rw [if_neg (show ¬998 ≤ q by omega)]
    grind
  · have := Int.mul_nonneg (show 0 ≤ q-k by omega) (show 0 ≤ 1332-q by omega)
    rw [if_pos (show 998 ≤ q by omega)]
    grind
def heavyCount := tot X.palette X.large

theorem totalPrice (k : Int) (hk : 997 < k)
    (s : ∀ r ∈ X.palette, X.Q r ≤ 1332-k ∨ k ≤ X.Q r) :
    5*k*(2*X.collisionCount) + (-(5*k*1332))*X.heavyCount ≤ 864*X.T ∧
    5*k*1332*X.heavyCount + (-(5*k))*(2*X.collisionCount) ≤ 864*X.T := by
  have step (r : K) (hr : r ∈ X.palette) :=
    pairPrice _ _ _ (X.curveExtra r).1 (X.curveExtra r).2.1 (X.curveExtra r).2.2 hk (s r hr)
  unfold heavyCount T
  rw [← X.qTotal,← linearSum,← linearSum,← scale]
  exact ⟨mono _ _ _ (fun r hr => (step r hr).1),mono _ _ _ (fun r hr => (step r hr).2)⟩

theorem necessaryBalance (bad : X.Counter) : 5163 ≤ X.collisionCount := by
  by_cases sm : X.collisionCount ≤ 5162
  · have u : X.T ≤ 2100 := (X.endData bad sm).1
    have low := X.necessarySquare bad
    have price := X.totalPrice 1132 (by decide)
      (fun r hr => gapNum _ _ (X.radiusBudget r hr) u)
    by_cases h : X.heavyCount ≤ 7 <;> omega
  · omega

theorem rainbowBalance (small : X.collisionCount ≤ 5162) :
    ∃ ys : List V, ys.Nodup ∧ ys.length=5 ∧ ¬X.witness ys := by
  apply Classical.byContradiction
  intro n
  have bad : X.Counter := by
    intro ys nd sz
    exact Classical.byContradiction (fun h => n ⟨ys,nd,sz,h⟩)
  have := X.necessaryBalance bad
  omega
#print axioms necessaryBalance
#print axioms rainbowBalance

theorem endpointNum (S H T : Int) (J : Nat)
    (cost : 4568760+5*T+596*H+276*(J:Int) ≤ 896*S ∧
      4568760+4*T ≤ 876*S+724*H+44*(J:Int)) (s : S ≤ 5163) :
    T ≤ 2285 := by
  by_cases k : H ≤ 75
  · omega
  by_cases j : H ≤ 76
  · by_cases i : J ≤ 1 <;> omega
  · omega

theorem regimeGap (q t : Int) (s : t ≤ 2285) (g : q*(1332-q) ≤ 108*t) : q ≤ 222 ∨ 1110 ≤ q := by
  by_cases a : q ≤ 222
  · exact Or.inl a
  by_cases b : 1110 ≤ q
  · exact Or.inr b
  have := Int.mul_nonneg (show 0 ≤ q-223 by omega) (show 0 ≤ 1109-q by omega)
  grind

theorem regime (bad : X.Counter) (sm : X.collisionCount ≤ 5163) :
    X.T ≤ 2285 ∧ X.heavyCount=8 ∧
    ∀ r ∈ X.palette, X.Q r ≤ 222 ∨ 1110 ≤ X.Q r := by
  have t : X.T ≤ 2285 := endpointNum _ _ _ _ (X.dual bad) sm
  have s (r : K) (hr : r ∈ X.palette) : X.Q r ≤ 222 ∨ 1110 ≤ X.Q r := by
    exact regimeGap _ _ t (X.radiusBudget r hr)
  have := X.totalPrice 1110 (by decide) s
  have := X.necessaryBalance bad
  exact ⟨t,by omega,s⟩

omit [IsCharP K 0] in
theorem fullSpoke {a : V} {r : K} (h : X.q a r=36) (b : V) (ne : b ≠ a) :
    X.degree a r b=2 := by
  have eq : ((ns a).filter (testP (fun i => X.degree a r i=2))).length = (ns a).length := by
    rw [len]
    exact Int.ofNat_inj.mp h
  have same := (List.filter_sublist (p:=testP (fun i => X.degree a r i=2)) (l:=ns a)).eq_of_length eq
  have hb := (mem a b).mpr ne
  rw [← same] at hb
  have h2 := (List.mem_filter.mp hb).2
  simpa only [testP,decide_eq_true_eq] using h2

theorem neighborFloor (a : V) (r : K) :
    X.fullAt r ≤ X.q a r + X.fullFlag a r := by
  let f := (X.repeated r).edge a
  let g := fun b => if a=b then (1:Int) else 0
  have t := mono all (fun b => X.fullFlag b r)
    (fun b => 1*f b + X.fullFlag a r*g b) (by
      intro b _
      by_cases e : a=b
      · subst b; simp [f,g,Graph37.Graph.loopless]
      · have d : X.q b r=36 → X.degree a r b=2 := by
          intro h
          rw [X.chordSym]
          exact X.fullSpoke h a e
        simp only [f,g,repeated,fullFlag,if_neg e]
        split <;> split <;> grind)
  have eg : tot all g = 1 := by
    rw [← single all (List.nodup_finRange _) a (List.mem_finRange _)]
    apply Fan.equalSum
    intro b _; unfold g; split <;> grind
  have ef : tot all f = X.q a r := X.repDegree a r
  rw [linearSum _ f g,eg,ef,Int.one_mul,Int.mul_one] at t
  exact t

theorem localDense (q m p w : Int) (qm : q ≤ m) (q0 : 22 ≤ q) (q1 : q ≤ 36)
    (b : 2*m ≤ 36+q) (c : p+2*q ≤ m*(m-1)) (t : 4*q ≤ w+2*m) :
    let e := 34*m+32*q-2*p+w-2*q
    10*(36-q) ≤ e ∧ (30 ≤ q → 14*(36-q) ≤ e) ∧
      (30 ≤ q → q < 36 → 32 ≤ e) ∧ (q=35 → 70 ≤ e) := by
  dsimp only
  have h := Int.mul_nonneg (show 0 ≤ 36+q-2*m by omega)
    (show 0 ≤ 2*m+q+2 by omega)
  have u := Int.mul_nonneg (show 0 ≤ 36-q by omega) (show 0 ≤ q-22 by omega)
  have v : 30 ≤ q → 0 ≤ (36-q)*(q-30) :=
    fun a => Int.mul_nonneg (by omega) (by omega)
  have z : 30 ≤ q → q ≤ 34 → 0 ≤ (34-q)*(q-30) :=
    fun a d => Int.mul_nonneg (by omega) (by omega)
  have eq : q=35 → m=35 := by omega
  grind

theorem dense (a : V) (r : K) (l : 22 ≤ X.q a r) :
    10*(36-X.q a r) ≤ X.excess a r ∧
    (30 ≤ X.q a r → 14*(36-X.q a r) ≤ X.excess a r) ∧
    (30 ≤ X.q a r → X.q a r < 36 → 32 ≤ X.excess a r) ∧
    (X.q a r=35 → 70 ≤ X.excess a r) := by
  obtain ⟨_,_,q1,b⟩ := X.limits a r
  have w := (bin (ns a) (X.degree a r) (fun i _ => X.cap a i r)).1
  have h := X.handshake a r
  have qm : X.q a r ≤ X.m a r := by unfold q; unfold num at *; omega
  exact localDense _ _ _ _ qm l q1 b (X.poolBound a r) (X.requestBound a r)

theorem sumFloor (f g : V → Int) (k c : Int) (h : ∀ a, c-k*f a ≤ g a) :
    37*c-k*tot all f ≤ tot all g := by
  have t := boundedSum all (fun i => (-1)*g i+(-k)*f i) (-c) (by
    intro i
    have := h i
    grind)
  rw [linearSum,show all.length=37 from List.length_finRange] at t
  change (-1)*tot all g + (-k)*tot all f ≤ -c*37 at t
  grind

omit [IsCharP K 0] in
theorem floorPrice (r : K) (k : Int)
    (h : ∀ a, k*(36-X.q a r) ≤ X.excess a r) :
    k*(1332-X.Q r) ≤ X.extra r := by
  have := sumFloor (fun a => X.q a r) (fun a => X.excess a r) k (k*36)
    (by intro a; rw [← Int.mul_sub]; exact h a)
  unfold extra Q
  grind

theorem flagPrice (r : K) (k : Int)
    (h : ∀ a, X.q a r < 36 → k ≤ X.excess a r) :
    k*(37-X.fullAt r) ≤ X.extra r := by
  have := sumFloor (fun a => X.fullFlag a r) (fun a => X.excess a r) k k (by
    intro a
    have := (X.residue a r).1
    have := (X.limits a r).2.2.1
    unfold fullFlag
    split
    · simp; assumption
    · rw [Int.mul_zero,Int.sub_zero]; apply h; omega)
  unfold extra fullAt
  grind

theorem allNear (r : K) (k : Int) (l : k ≤ X.fullAt r) (u : k ≤ 36) (a : V) : k ≤ X.q a r := by
  have t := X.neighborFloor a r
  unfold fullFlag at t
  split at t <;> omega

theorem basePrice (r : K) (h : 1282 ≤ X.Q r) (l : X.fullAt r ≤ 24) : 390 ≤ X.extra r := by
  by_cases ex : ∃ a, X.q a r=36
  · obtain ⟨a,ha⟩ := ex
    have := X.flagPrice r 30 (fun i => (X.residue i r).2 (X.reaches ha i))
    omega
  · have u := mono all (fun i => 15*X.q i r) (fun i => 16*X.excess i r) (by
      intro i _
      have d := X.density i r
      rw [fullFlag,if_neg (show X.q i r ≠ 36 from fun e => ex ⟨i,e⟩)] at d
      omega)
    rw [scale,scale] at u
    change 15*X.Q r ≤ 16*X.extra r at u
    omega

theorem densePrice (r : K) (l : 1282 ≤ X.Q r) (u : X.Q r < 1332) :
    123*(1332-X.Q r)+1080 ≤ 20*X.extra r := by
  by_cases sm : X.fullAt r ≤ 24
  · have := X.basePrice r l sm
    omega
  have high := X.allNear r 25 (by omega) (by decide)
  have p := X.floorPrice r 10 (fun a => (X.dense a r (by have := high a; omega)).1)
  have pos := X.flagPrice r 30 (fun a => (X.residue a r).2 (by have := high a; omega))
  by_cases h : X.fullAt r ≤ 29
  · omega
  have hi := X.allNear r 30 (by omega) (by decide)
  have z (a : V) := X.dense a r (show 22 ≤ X.q a r by have := hi a; omega)
  have p2 := X.floorPrice r 14 (fun a => (z a).2.1 (hi a))
  have p3 := X.flagPrice r 32 (fun a => (z a).2.2.1 (hi a))
  by_cases e : X.fullAt r ≤ 34
  · omega
  have hi2 := X.allNear r 35 (by omega) (by decide)
  have p4 := X.floorPrice r 70 (by
    intro a
    have := hi2 a
    have := (X.residue a r).1
    by_cases q : X.q a r=35
    · have := (z a).2.2.2 q; omega
    · omega)
  omega

theorem middlePrice (q g : Int) (l : 1110 ≤ q) (u : q ≤ 1282)
    (b : 5*(q*(1332-q)) ≤ 864*g) :
    123*(1332-q)+1080 ≤ 20*g := by
  have := Int.mul_nonneg (show 0 ≤ q-1110 by omega) (show 0 ≤ 1282-q by omega)
  grind

def entire (r : K) : Int := if X.Q r=1332 then 1 else 0
def entireCount := tot X.palette X.entire

theorem fixedPrice (r : K) (s : X.Q r ≤ 222 ∨ 1110 ≤ X.Q r) :
    164916*X.large r+(-123)*X.Q r ≤ 20*X.extra r+1080*X.entire r := by
  obtain ⟨l,u,b⟩ := X.curveExtra r
  have := X.radiusBound r
  have z : 0 ≤ X.extra r := by
    have t := Int.mul_nonneg l (show 0 ≤ 1332-X.Q r by omega)
    omega
  unfold large entire
  by_cases e : X.Q r = 1332
  · split <;> omega
  rcases s with h|h
  · split <;> omega
  have t : 123*(1332-X.Q r)+1080 ≤ 20*X.extra r := by
    by_cases i : X.Q r ≤ 1282
    · exact middlePrice _ _ h i b
    · exact X.densePrice r (by omega) (by omega)
  split <;> omega

theorem fourEntire (bad : X.Counter) (sm : X.collisionCount ≤ 5163) :
    4 ≤ X.entireCount := by
  obtain ⟨t,n,s⟩ := X.regime bad sm
  have z := mono X.palette (fun r => 164916*X.large r+(-123)*X.Q r)
    (fun r => 20*X.extra r+1080*X.entire r) (fun r hr => X.fixedPrice r (s r hr))
  rw [linearSum _ X.large X.Q,linearSum _ X.extra X.entire,X.qTotal] at z
  change 164916*X.heavyCount+(-123)*(2*X.collisionCount) ≤ 20*X.T+1080*X.entireCount at z
  omega

theorem saturation (r : K) (h : X.Q r=1332) (a : V) : X.q a r=36 := by
  by_cases eq : X.q a r=36
  · exact eq
  let f := fun b => if a=b then (1:Int) else 0
  have eg : tot all f = 1 := by
    rw [← single all (List.nodup_finRange _) a (List.mem_finRange _)]
    apply Fan.equalSum
    intro b _; unfold f; split <;> grind
  have t := boundedSum all (fun b => 1*X.q b r+1*f b) 36 (by
    intro b
    have := (X.limits b r).2.2.1
    unfold f
    split
    · subst b; omega
    · omega)
  rw [linearSum _ (fun b => X.q b r) f,eg,show all.length=37 from List.length_finRange] at t
  change 1*X.Q r + 1*1 ≤ 36*((37:Nat):Int) at t
  omega

theorem universalRadii (bad : X.Counter) (sm : X.collisionCount ≤ 5163) :
    ∃ rs : List K, rs.Nodup ∧ 4 ≤ rs.length ∧
      ∀ r ∈ rs, ∀ a b : V, a ≠ b → ∃ c e, c ≠ e ∧ X.tri a b c r ∧ X.tri a b e r := by
  let rs := X.palette.filter (fun r => decide (X.Q r=1332))
  have size (xs : List K) :
      ((xs.filter (fun r => decide (X.Q r=1332))).length:Int) = tot xs X.entire := by
    induction xs with
    | nil => rfl
    | cons r xs ih =>
      by_cases h : X.Q r=1332 <;> simp [tot,entire,h] at ih ⊢ <;> omega
  have sz : (rs.length:Int) = X.entireCount := size _
  have := X.fourEntire bad sm
  refine ⟨rs,(X.paletteSpec 0 0 0).1.sublist List.filter_sublist,by omega,?_⟩
  intro r hr a b ab
  have h := (List.mem_filter.mp hr).2
  simp only [decide_eq_true_eq] at h
  exact (X.two _ _ _).mp (X.fullSpoke (X.saturation r h a) b ab.symm)
#print axioms fourEntire
#print axioms universalRadii
end Config
end
end Sites827
namespace Sites827
open HullLoss827 LinkSlots Plane827
noncomputable section
open Classical Lean.Grind
set_option maxHeartbeats 2000000
variable {K : Type} [Field K] [IsCharP K 0]

/-- Equal-radius form of the 37-circle instance of Pinchasi's theorem.
No axiom is introduced. Over the reals the stated crossing condition
implies a positive radius and one can rescale to unit radius. -/
def Ordinary37 (K : Type) [Field K] : Prop :=
  ∀ (p : V → Pt K) (r : K), (∀ i j, p i=p j → i=j) →
    (∀ i j, i ≠ j → ∃ u v : Pt K, u ≠ v ∧ d (p i) u=r ∧ d (p j) u=r ∧
      d (p i) v=r ∧ d (p j) v=r) →
    ∃ i j u, i ≠ j ∧ d (p i) u=r ∧ d (p j) u=r ∧
      ∀ k, d (p k) u=r → k=i ∨ k=j

namespace Config
variable (X : Config K)

theorem centers {a b : V} {r : K} (h : X.degree a r b=2) :
    ∃ c e u v, good a b c ∧ good a b e ∧ u ≠ v ∧
      on3 (X.pt a) (X.pt b) (X.pt c) u r ∧ on3 (X.pt a) (X.pt b) (X.pt e) v r := by
  obtain ⟨c,e,ne,p,q⟩ := (X.two a b r).mp h
  have i := ((X.spec _ _ _ _).mp p).1
  have j := ((X.spec _ _ _ _).mp q).1
  obtain ⟨u,hu⟩ := p.2.2.2.2.2.2
  obtain ⟨v,hv⟩ := q.2.2.2.2.2.2
  refine ⟨c,e,u,v,i,j,?_,hu,hv⟩
  intro eq
  subst v
  exact ne (X.inj (X.four p.1 p.2.1 p.2.2.1 q.2.2.1 p.2.2.2.1 p.2.2.2.2.1
    p.2.2.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 hu hv))

theorem third {a b : V} {r : K} (h : X.degree a r b=2)
    (w : Pt K) (i : d (X.pt a) w=r) (j : d (X.pt b) w=r) :
    ∃ k, a ≠ k ∧ b ≠ k ∧ d (X.pt k) w=r := by
  obtain ⟨c,e,u,v,g,t,ne,hu,hv⟩ := X.centers h
  rcases threeCenters (X.sep a b g.1) hu.1 hu.2.1 hv.1 hv.2.1 i j with eq|eq|eq
  · exact False.elim (ne eq)
  · exact ⟨c,g.2.1,g.2.2,eq ▸ hu.2.2⟩
  · exact ⟨e,t.2.1,t.2.2,eq ▸ hv.2.2⟩

theorem noUniversal (ordinary : Ordinary37 K) (r : K) : X.Q r < 1332 := by
  have bound := (X.curveExtra r).2.1
  apply Int.lt_of_not_ge
  intro high
  have full := X.saturation r (Int.le_antisymm bound high)
  have both (i j : V) (ne : i ≠ j) := X.fullSpoke (full i) j ne.symm
  obtain ⟨i,j,u,n,h,k,only⟩ := ordinary X.pt r (fun _ _ => X.inj) (by
    intro i j ne
    obtain ⟨_,_,u,v,_,_,uv,p,q⟩ := X.centers (both i j ne)
    exact ⟨u,v,uv,p.1,p.2.1,q.1,q.2.1⟩)
  obtain ⟨c,ic,jc,m⟩ := X.third (both i j n) u h k
  exact (only c m).elim ic.symm jc.symm

theorem nextBound (ordinary : Ordinary37 K) (bad : X.Counter) : 5164 ≤ X.collisionCount := by
  by_cases sm : X.collisionCount ≤ 5163
  · have u := X.fourEntire bad sm
    have t := boundedSum X.palette X.entire 0 (by
      intro r
      rw [entire,if_neg (Int.ne_of_lt (X.noUniversal ordinary r))]; decide)
    rw [Int.zero_mul] at t
    change X.entireCount ≤ 0 at t
    omega
  · omega
#print axioms noUniversal
#print axioms nextBound

theorem numSmall (q m p w : Int) (qm : q ≤ m) (q0 : 13 ≤ q) (q1 : q ≤ 35)
    (b : 2*m ≤ 36+q) (c : p+2*q ≤ m*(m-1)) (t : 4*q ≤ w+2*m) :
    let e := 34*m+32*q-2*p+w-2*q
    46+9*(36-q) ≤ 2*e ∧ (34 ≤ q → 16*(36-q) ≤ e) := by
  dsimp only
  have h := Int.mul_nonneg (show 0 ≤ 36+q-2*m by omega)
    (show 0 ≤ 2*m+q+2 by omega)
  have z : q ≤ 34 → 0 ≤ (34-q)*(q-13) :=
    fun d => Int.mul_nonneg (by omega) (by omega)
  have eq : q=35 → m=35 := by omega
  by_cases a : q=35
  · have := eq a
    rw [this] at c
    omega
  · have := z (by omega)
    constructor
    · grind
    · intro k
      have := Int.mul_nonneg (show 0 ≤ 36-q by omega) (show 0 ≤ q-34 by omega)
      grind

theorem pointCost (a : V) (r : K) (l : 13 ≤ X.q a r) :
    46*(1-X.fullFlag a r)+9*(36-X.q a r) ≤ 2*X.excess a r ∧
    (34 ≤ X.q a r → 16*(36-X.q a r) ≤ X.excess a r) := by
  obtain ⟨_,_,q1,b⟩ := X.limits a r
  have w := (bin (ns a) (X.degree a r) (fun i _ => X.cap a i r)).1
  have h := X.handshake a r
  have qm : X.q a r ≤ X.m a r := by unfold q; unfold num at *; omega
  unfold fullFlag
  split
  · have := (X.residue a r).1; omega
  · have h := numSmall _ _ _ _ qm l (by omega) b (X.poolBound a r) (X.requestBound a r)
    constructor
    · have h1 : 46+9*(36-X.q a r) ≤ 2*X.excess a r := h.1
      omega
    · exact h.2

theorem midSize (r : K) (lo : 13 ≤ X.fullAt r) :
    46*(37-X.fullAt r)+9*(1332-X.Q r) ≤ 2*X.extra r := by
  have h := sumFloor (fun a => 46*X.fullFlag a r+9*X.q a r)
    (fun a => 2*X.excess a r) 1 370 (by
      intro a
      have := (X.pointCost a r (X.allNear r 13 lo (by decide) a)).1
      omega)
  rw [linearSum _ (fun a => X.fullFlag a r) (fun a => X.q a r),scale] at h
  change 37*370-1*(46*X.fullAt r+9*X.Q r) ≤ 2*X.extra r at h
  omega

theorem smallCost (r : K) (l : 1248 ≤ X.Q r) (u : X.Q r < 1332) :
    8*(1332-X.Q r)+48 ≤ X.extra r ∧
    578*(1332-X.Q r)+6100 ≤ 100*X.extra r := by
  by_cases sm : X.fullAt r ≤ 12
  · by_cases ex : ∃ a, X.q a r=36
    · obtain ⟨a,ha⟩ := ex
      have := X.flagPrice r 30 (fun i => (X.residue i r).2 (X.reaches ha i))
      omega
    · skip
      have t := mono all (fun i => 15*X.q i r) (fun i => 16*X.excess i r) (by
        intro i _
        have d := X.density i r
        rw [fullFlag,if_neg (show X.q i r ≠ 36 from fun e => ex ⟨i,e⟩)] at d
        omega)
      rw [scale,scale] at t
      change 15*X.Q r ≤ 16*X.extra r at t
      omega
  have m := X.midSize r (by omega)
  by_cases low : X.fullAt r ≤ 21
  · omega
  have hi := X.allNear r 22 (by omega) (by decide)
  have z (a : V) := X.dense a r (hi a)
  have p := X.floorPrice r 10 (fun a => (z a).1)
  have pos := X.flagPrice r 30 (fun a => (X.residue a r).2 (by have := hi a; omega))
  by_cases h : X.fullAt r ≤ 29
  · omega
  have hi2 := X.allNear r 30 (by omega) (by decide)
  have p2 := X.floorPrice r 14 (fun a => (z a).2.1 (hi2 a))
  have p3 := X.flagPrice r 32 (fun a => (z a).2.2.1 (hi2 a))
  by_cases e : X.fullAt r ≤ 33
  · omega
  have hi3 := X.allNear r 34 (by omega) (by decide)
  have p4 := X.floorPrice r 16 (fun a =>
    (X.pointCost a r (by have := hi a; omega)).2 (hi3 a))
  by_cases h34 : X.fullAt r = 34
  · omega
  have hi4 := X.allNear r 35 (by omega) (by decide)
  have p5 := X.floorPrice r 70 (by
    intro a
    have := hi4 a
    have := (X.residue a r).1
    by_cases q : X.q a r=35
    · have := (z a).2.2.2 q; omega
    · omega)
  omega

theorem capNum (S H T : Int) (J : Nat)
    (cost : 4568760+5*T+596*H+276*(J:Int) ≤ 896*S ∧
      4568760+4*T ≤ 876*S+724*H+44*(J:Int)) (s : S ≤ 5164) :
    T ≤ 2493 := by
  by_cases k : H ≤ 75
  · omega
  by_cases j : H ≤ 76
  · by_cases i : J ≤ 1 <;> omega
  · omega

theorem gapOrdinary (q t : Int) (s : t ≤ 2493) (g : q*(1332-q) ≤ 108*t) :
    q ≤ 248 ∨ 1084 ≤ q := by
  by_cases a : q ≤ 248
  · exact Or.inl a
  by_cases b : 1084 ≤ q
  · exact Or.inr b
  have := Int.mul_nonneg (show 0 ≤ q-249 by omega) (show 0 ≤ 1083-q by omega)
  grind

theorem wide (q g : Int) (l : 1084 ≤ q) (u : q ≤ 1248)
    (b : 5*(q*(1332-q)) ≤ 864*g) :
    8*(1332-q)+48 ≤ g+477 ∧ 578*(1332-q)+12000 ≤ 100*g := by
  have := Int.mul_nonneg (show 0 ≤ q-1084 by omega) (show 0 ≤ 1248-q by omega)
  grind

def broad (r : K) : Int := if 998 ≤ X.Q r ∧ X.Q r ≤ 1248 then 1 else 0
def broadCount := tot X.palette X.broad

theorem prices (r : K) (u : X.Q r < 1332) (s : X.Q r ≤ 248 ∨ 1084 ≤ X.Q r) :
    10704*X.large r+(-8)*X.Q r ≤ 1*X.extra r+477*X.broad r ∧
    775996*X.large r+(-578)*X.Q r ≤ 100*X.extra r+(-5900)*X.broad r := by
  obtain ⟨l,_,b⟩ := X.curveExtra r
  have z : 0 ≤ X.extra r := by
    have := Int.mul_nonneg l (show 0 ≤ 1332-X.Q r by omega)
    omega
  unfold large broad
  rcases s with h|h
  · rw [if_neg (show ¬ 998 ≤ X.Q r by omega),if_neg (show ¬(998 ≤ X.Q r ∧ X.Q r ≤ 1248) by omega)]
    omega
  rw [if_pos (show 998 ≤ X.Q r by omega)]
  by_cases e : X.Q r ≤ 1248
  · have := wide _ _ h e b
    rw [if_pos (show 998 ≤ X.Q r ∧ X.Q r ≤ 1248 by omega)]
    omega
  · have := X.smallCost r (by omega) u
    rw [if_neg (show ¬ (998 ≤ X.Q r ∧ X.Q r ≤ 1248) by omega)]
    omega

theorem forceEntire (bad : X.Counter) (sm : X.collisionCount ≤ 5164) :
    ∃ r ∈ X.palette, X.Q r=1332 := by
  have t : X.T ≤ 2493 := capNum _ _ _ _ (X.dual bad) sm
  have s (r : K) (hr : r ∈ X.palette) :=
    gapOrdinary _ _ t (X.radiusBudget r hr)
  have := X.totalPrice 1084 (by decide) s
  have := X.necessaryBalance bad
  have n : X.heavyCount=8 := by omega
  apply Classical.byContradiction
  intro no
  have p (r : K) (hr : r ∈ X.palette) := X.prices r (by
    have := (X.curveExtra r).2.1
    have ne : X.Q r ≠ 1332 := fun e => no ⟨r,hr,e⟩
    omega) (s r hr)
  have left : 10704*X.heavyCount+(-8)*(2*X.collisionCount) ≤ 1*X.T+477*X.broadCount := by
    unfold heavyCount T broadCount
    rw [← X.qTotal,← linearSum,← linearSum]
    exact mono _ _ _ (fun r hr => (p r hr).1)
  have right : 775996*X.heavyCount+(-578)*(2*X.collisionCount) ≤ 100*X.T+(-5900)*X.broadCount := by
    unfold heavyCount T broadCount
    rw [← X.qTotal,← linearSum,← linearSum]
    exact mono _ _ _ (fun r hr => (p r hr).2)
  by_cases k : X.broadCount ≤ 1 <;> omega

theorem necessaryOrdinary (ordinary : Ordinary37 K) (bad : X.Counter) :
    5165 ≤ X.collisionCount := by
  by_cases s : X.collisionCount ≤ 5164
  · obtain ⟨r,_,e⟩ := X.forceEntire bad s
    have := X.noUniversal ordinary r
    omega
  · omega
#print axioms forceEntire
#print axioms necessaryOrdinary

theorem rainbowOrdinary (ordinary : Ordinary37 K) (small : X.collisionCount ≤ 5164) :
    ∃ ys : List V, ys.Nodup ∧ ys.length=5 ∧ ¬X.witness ys := by
  apply Classical.byContradiction
  intro n
  have bad : X.Counter := by
    intro ys nd sz
    exact Classical.byContradiction (fun h => n ⟨ys,nd,sz,h⟩)
  have := X.necessaryOrdinary ordinary bad
  omega
end Config

/-- Pinchasi, Discrete & Computational Geometry 28 (2002), Theorem 1.1,
specialized to 37 centers. The exceptional arrangement has only four. -/
def Unit37 (K : Type) [Field K] : Prop :=
  ∀ p : V → Pt K, (∀ i j, p i=p j → i=j) →
    (∀ i j, i ≠ j → ∃ u : Pt K, d (p i) u=1 ∧ d (p j) u=1) →
    ∃ i j u, i ≠ j ∧ d (p i) u=1 ∧ d (p j) u=1 ∧
      ∀ k, d (p k) u=1 → k=i ∨ k=j

def dilate (s : K) (p : Pt K) : Pt K := (s*p.1,s*p.2)

omit [IsCharP K 0] in
theorem scaleDist (s : K) (x y : Pt K) :
    d (dilate s x) (dilate s y) = s*s*d x y := by
  simp only [d,dilate]; grind

omit [IsCharP K 0] in
theorem undo (s : K) (hs : s ≠ 0) (p : Pt K) :
    dilate s (dilate s⁻¹ p)=p ∧ dilate s⁻¹ (dilate s p)=p := by
  simp only [dilate]; grind

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem distPositive (p q : Pt K) (h : p ≠ q) : 0 < d p q := by
  have ne : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by grind
  unfold d
  have aux (x : K) : 0 ≤ x^2 ∧ (x ≠ 0 → 0 < x^2) := by
    by_cases v : 0 < x
    · have := OrderedRing.mul_pos v v
      grind
    by_cases z : x=0
    · subst x; simp; grind
    have := OrderedRing.mul_pos (show 0 < -x by grind) (show 0 < -x by grind)
    grind
  have := aux (p.1-q.1)
  have := aux (p.2-q.2)
  grind

theorem unitToOrdinary (root : ∀ t : K, 0 < t → ∃ s, s*s=t)
    (unit : Unit37 K) : Ordinary37 K := by
  intro p r inj meet
  obtain ⟨u,v,ne,hu,_,hv,_⟩ := meet 0 1 (by decide)
  have pos : 0 < r := by
    by_cases h : p 0=u
    · have t := distPositive (p 0) v (by rw [h]; exact ne)
      exact hv ▸ t
    · exact hu ▸ distPositive (p 0) u h
  obtain ⟨s,hs⟩ := root r pos
  have nz : s ≠ 0 := by grind
  let f := fun i => dilate s⁻¹ (p i)
  have unique (i j : V) (eq : f i=f j) : i=j := by
    apply inj
    have t := congrArg (dilate s) eq
    unfold f at t
    rwa [(undo s nz _).1,(undo s nz _).1] at t
  have law (i : V) (x : Pt K) : d (p i) (dilate s x)=r ↔ d (f i) x=1 := by
    have t := scaleDist s (f i) x
    have same : dilate s (f i)=p i := (undo s nz _).1
    rw [same,hs] at t
    have nr : r ≠ 0 := by grind
    grind
  obtain ⟨i,j,x,ij,a,b,only⟩ := unit f unique (by
    intro i j n
    obtain ⟨y,_,_,a,b,_,_⟩ := meet i j n
    refine ⟨dilate s⁻¹ y,(law i _).mp ?_,(law j _).mp ?_⟩
    · rwa [(undo s nz _).1]
    · rwa [(undo s nz _).1])
  exact ⟨i,j,dilate s x,ij,(law i x).mpr a,(law j x).mpr b,
    fun k e => only k ((law k x).mp e)⟩

theorem Config.fromUnitCircles (X : Config K)
    (root : ∀ t : K, 0 < t → ∃ s, s*s=t) (unit : Unit37 K) :
    (X.Counter → 5165 ≤ X.collisionCount) ∧
    (X.collisionCount ≤ 5164 → ∃ ys : List V, ys.Nodup ∧ ys.length=5 ∧ ¬X.witness ys) :=
  ⟨X.necessaryOrdinary (unitToOrdinary root unit),X.rainbowOrdinary (unitToOrdinary root unit)⟩

#print axioms unitToOrdinary
#print axioms Config.fromUnitCircles
end
end Sites827
namespace Sites827
open HullLoss827 LinkSlots Plane827
noncomputable section
open Classical Lean.Grind
set_option maxHeartbeats 3000000
namespace Config
variable {K : Type} [Field K] [IsCharP K 0] (X : Config K)
theorem localNumStrong (m q p w : Int) (qm : q ≤ m) (q0 : 0 ≤ q) (q1 : q ≤ 36)
    (b : 2*m ≤ 36+q) (c : p+2*q ≤ m*(m-1))
    (z : 0 ≤ w) (t : 4*q ≤ w+2*m) :
    16*gap m ≤ 34*m+32*q-2*p+w-2*q ∧
    23*(36*q-q*q) ≤ 34*(34*m+32*q-2*p+w-2*q + 16*gap m) := by
  have sq : 0 ≤ q*q := Int.mul_nonneg q0 q0
  by_cases h : m ≤ 18
  · have u := Int.mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ 18-m by omega)
    have v : 0 ≤ gap m := by unfold gap; omega
    constructor
    · by_cases s : m ≤ 9
      · have d : gap m = m := by unfold gap delta; omega
        have := Int.mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ 9-m by omega)
        grind
      · have d : gap m = 18-m := by unfold gap delta; omega
        have := Int.mul_nonneg (show 0 ≤ m-9 by omega) (show 0 ≤ 18-m by omega)
        grind
    · grind
  have u := Int.mul_nonneg (show 0 ≤ q-2*m+36 by omega) (show 0 ≤ q+2*m-36 by omega)
  by_cases s : m ≤ 27
  · have d : gap m = m-18 := by unfold gap delta; omega
    have := Int.mul_nonneg (show 0 ≤ m-18 by omega) (show 0 ≤ 27-m by omega)
    have := Int.mul_nonneg (show 0 ≤ m-19 by omega) (show 0 ≤ m-18 by omega)
    constructor
    · by_cases s2 : m ≤ 24
      · have := Int.mul_nonneg (show 0 ≤ m-18 by omega) (show 0 ≤ 24-m by omega)
        grind
      · have := Int.mul_nonneg (show 0 ≤ m-24 by omega) (show 0 ≤ 27-m by omega)
        grind
    · grind
  · have d : gap m = 36-m := by unfold gap delta; omega
    have := Int.mul_nonneg (show 0 ≤ m-27 by omega) (show 0 ≤ 36-m by omega)
    have := Int.mul_nonneg (show 0 ≤ 36-m by omega) (show 0 ≤ 36-m by omega)
    constructor <;> grind

theorem penaltyStrong (a : V) (r : K) :
    16*gap (X.m a r) ≤ X.excess a r ∧
    23*(36*X.q a r-X.q a r*X.q a r) ≤ 34*(X.excess a r+16*gap (X.m a r)) := by
  obtain ⟨_,q0,q1,b⟩ := X.limits a r
  have w := (bin (ns a) (X.degree a r) (fun i _ => X.cap a i r)).1
  have h := X.handshake a r
  have qm : X.q a r ≤ X.m a r := by unfold q; unfold num at *; omega
  exact localNumStrong _ _ _ _ qm q0 q1 b (X.poolBound a r) (by omega) (X.requestBound a r)

theorem apexCurveStrong (r : K) (hr : r ∈ X.palette) (a : V) :
    23*(36*X.q a r-X.q a r*X.q a r) ≤ 34*X.apexCost a := by
  have h := payOther X.palette (X.m a) (X.excess a) (fun i => (X.penaltyStrong a i).1) r hr (X.totalM a)
  have := (X.penaltyStrong a r).2
  unfold apexCost
  omega
theorem numBudgetStrong (q g z : Int) (b : 0 ≤ q ∧ q ≤ 36*((37:Nat):Int))
    (h : 23*(36*q+(-1)*z) ≤ 34*g) (m : 72*z ≤ 1260*q+q*q) :
    0 ≤ q ∧ q ≤ 1332 ∧ 23*(q*(1332-q)) ≤ 2448*g := by
  rw [Int.mul_sub,Int.mul_comm q 1332]
  omega

theorem graphBudgetStrong (D : Graph37.Graph) (f g : V → Int)
    (eq : ∀ a, D.d a = f a) (lim : ∀ a, 0 ≤ f a ∧ f a ≤ 36)
    (ll : ∀ a, 23*(36*f a+(-1)*(f a*f a)) ≤ 34*g a) :
    0 ≤ tot all f ∧ tot all f ≤ 1332 ∧
    23*(tot all f*(1332-tot all f)) ≤ 2448*tot all g := by
  let sq := fun a => f a*f a
  have t := mono all (fun a => 23*(36*f a + (-1)*sq a)) (fun a => 34*g a)
    (fun a _ => by have := ll a; unfold sq; omega)
  rw [scale,linearSum _ f sq,scale] at t
  have m := D.moment
  change 72*tot all (fun i => D.d i * D.d i) ≤ 1260*tot all D.d + tot all D.d*tot all D.d at m
  rw [funext eq] at m
  have b (xs : List V) : 0 ≤ tot xs f ∧ tot xs f ≤ 36*xs.length := by
    clear m t
    induction xs with
    | nil => simp [tot]
    | cons a xs ih =>
      have h := lim a
      simp only [tot,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_one] at *
      omega
  have bound := b all
  rw [show all.length=37 from List.length_finRange] at bound
  exact numBudgetStrong (tot all f) (tot all g) (tot all sq) bound t m

theorem radiusBudgetStrong (r : K) (hr : r ∈ X.palette) :
    23*(X.Q r*(1332-X.Q r)) ≤ 2448*X.T := by
  have b := graphBudgetStrong (X.repeated r) (fun a => X.q a r) X.apexCost
    (fun a => X.repDegree a r) (fun a => ⟨(X.limits a r).2.1,(X.limits a r).2.2.1⟩)
    (fun a => by have := X.apexCurveStrong r hr a; omega)
  rw [X.tEq] at b
  change _ ∧ _ ∧ 23*(X.Q r*(1332-X.Q r)) ≤ 2448*X.T at b
  omega


theorem sideNum (q m g w : Int) (q0 : 0 ≤ q) (q1 : q ≤ 36)
    (b : 2*m ≤ 36+q) (c : 36*q-q*q ≤ 2*g)
    (z : 0 ≤ w) (t : 4*q ≤ w+2*m) :
    let d := 36-q
    (14 ≤ d → 6*(36-d) ≤ g+w-2*q) ∧
    (d < 14 → (34-d)*d ≤ 2*(g+w-2*q)) := by
  dsimp only
  constructor
  · intro l
    by_cases h : q ≤ 20
    · have := Int.mul_nonneg q0 (show 0 ≤ 20-q by omega)
      grind
    · have := Int.mul_nonneg (show 0 ≤ q-20 by omega) (show 0 ≤ 22-q by omega)
      grind
  · grind

def missingGraph (r : K) : Graph37.Graph where
  edge a b := if a=b then 0 else 1-(X.repeated r).edge a b
  binary := by
    intro i j
    have := (X.repeated r).binary i j
    split <;> omega
  symm := by intro i j; rw [(X.repeated r).symm]; split <;> split <;> grind
  loopless := by intro i; simp

theorem missD (r : K) (a : V) : (X.missingGraph r).d a = 36-X.q a r := by
  let f := (X.repeated r).edge a
  have t := Graph37.diag (fun b => 0*f b+(-1)*f b+1) 1 a
  rw [Graph37.linear] at t
  have eq : (X.missingGraph r).edge a =
      fun j => if a=j then 0*f j+(-1)*f j+1-1 else 0*f j+(-1)*f j+1 := by
    funext j
    change (if a=j then 0 else 1-f j) = _
    have v : f a=0 := (X.repeated r).loopless a
    split <;> grind
  have s : Graph37.sum f = X.q a r := X.repDegree a r
  rw [Graph37.Graph.d,eq,t,s]
  omega
end Config

namespace Deficit
open Graph37
variable (G : Graph)
def high (i : V) : Int := if 14 ≤ G.d i then 1 else 0
def H := sum (high G)
def a (i : V) := high G i * G.d i
def b (i : V) := (1-high G i)*G.d i
def flow (i j : V) := (1-high G i)*G.edge i j*high G j
def outflow (i : V) := sum (flow G i)
def incoming (i : V) := sum (fun j => flow G j i)
theorem bit (i : V) : high G i=0 ∨ high G i=1 := by unfold high; split <;> simp

theorem sumLe (f g : V → Int) (h : ∀ i, f i ≤ g i) : sum f ≤ sum g :=
  mono all _ _ (fun i _ => h i)

theorem flowBounds (i : V) : 0 ≤ outflow G i ∧ outflow G i ≤ b G i ∧ outflow G i ≤ H G := by
  have e : b G i = sum (fun j => (1-high G i)*G.edge i j) :=
    (scale all (G.edge i) (1-high G i)).symm
  rw [e]
  have z (j : V) := G.binary i j
  unfold outflow H flow
  refine ⟨nonneg _ ?_,sumLe _ _ ?_,sumLe _ _ ?_⟩ <;> intro j <;>
    rcases bit G i with h|h <;> rcases bit G j with k|k <;> have := z j <;> grind

theorem flowIn (i : V) : a G i ≤ (H G-1)*high G i + incoming G i := by
  by_cases e : high G i = 0
  · have eq : (fun j => flow G j i) = fun _ => (0:Int) := by
      funext j; simp [flow,e]
    unfold incoming a
    rw [eq,e]
    have := nonneg (fun _ => (0:Int)) (fun _ => Int.le_refl _)
    rw [Int.zero_mul,Int.mul_zero,Int.zero_add]; exact this
  have one := (bit G i).resolve_left e
  have u := sumLe (G.edge i)
    (fun j => (if i=j then high G j-1 else high G j)+flow G j i) (by
      intro j
      by_cases h : i=j
      · subst j; simp [one,flow,G.loopless]
      have := G.binary i j
      rw [if_neg h,flow,G.symm j i,one]
      rcases bit G j with k|k <;> grind)
  rw [Graph37.plus,diag] at u
  rw [a,one,Int.one_mul,Int.mul_one]
  exact u

theorem scalar (d h c e : Int) (lo : 0 ≤ d) (hi : d ≤ 36)
    (p : 14 ≤ d → 6*(36-d) ≤ e) (q : d < 14 → (34-d)*d ≤ 2*e)
    (hc : 0 ≤ c) (ch : c ≤ h) (cd : c ≤ ((1:Int)-(if 14 ≤ d then (1:Int) else 0))*d) :
    let i : Int := if 14 ≤ d then 1 else 0
    14*i ≤ i*d ∧ i*d ≤ 36*i ∧ 0 ≤ (1-i)*d ∧
    432*i + (-12)*(i*d)+20*((1-i)*d) ≤ 2*e ∧
    432*i + (-12)*(i*d)+(20-h)*((1-i)*d)+14*c ≤ 2*e := by
  dsimp only
  split
  next => grind
  next =>
    have ll : c ≤ d := by split at cd <;> omega
    have u := Int.mul_nonneg (show 0 ≤ 14-d by omega) (show 0 ≤ d-c by omega)
    have v := Int.mul_nonneg (show 0 ≤ h-c by omega) lo
    have := Int.mul_nonneg (show 0 ≤ 14-d by omega) lo
    grind

theorem finish (h x y c t : Int) (hn : 0 ≤ h) (xs : 14*h ≤ x) (xu : x ≤ 36*h)
    (yn : 0 ≤ y) (l : 84 ≤ x+y) (u : x+y ≤ 301)
    (cy : c ≤ y) (xc : x ≤ (h-1)*h+c)
    (s : 432*h+(-12)*x+20*y ≤ 2*t)
    (w : 432*h+(-12)*x+(20-h)*y+14*c ≤ 2*t) :
    (x+y ≤ 270 → 7*(x+y)+54 ≤ t) ∧ (x+y ≤ 250 → 7*(x+y)+84 ≤ t) ∧
    (250 < x+y → 4*(x+y)+834 ≤ t) := by
  have splitH : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 ∨ h=7 ∨ h=8 ∨ h=9 ∨
      h=10 ∨ h=11 ∨ h=12 ∨ h=13 ∨ h=14 ∨ h=15 ∨ h=16 ∨ h=17 ∨ h=18 ∨ h=19 ∨ h=20 ∨ h=21 := by omega
  rcases splitH with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst_vars <;> omega

theorem times (f : V → Int) (k : Int) : sum (fun i => k*f i) = k*sum f :=
  scale all f k

theorem estimate (e : V → Int) (lo : ∀ i, 0 ≤ G.d i) (hi : ∀ i, G.d i ≤ 36)
    (p : ∀ i, 14 ≤ G.d i → 6*(36-G.d i) ≤ e i)
    (q : ∀ i, G.d i < 14 → (34-G.d i)*G.d i ≤ 2*e i)
    (l : 84 ≤ sum G.d) (u : sum G.d ≤ 301) :
    (sum G.d ≤ 270 → 7*sum G.d+54 ≤ sum e) ∧ (sum G.d ≤ 250 → 7*sum G.d+84 ≤ sum e) ∧
    (250 < sum G.d → 4*sum G.d+834 ≤ sum e) := by
  have eq : sum G.d = sum (a G)+sum (b G) := by
    rw [← Graph37.plus]
    apply congrArg sum
    funext i; unfold a b; grind
  have z (i : V) := scalar _ _ _ _ (lo i) (hi i) (p i) (q i)
    (flowBounds G i).1 (flowBounds G i).2.2 (flowBounds G i).2.1
  rw [eq] at l u ⊢
  apply finish (H G) _ _ (sum (outflow G))
  · exact nonneg _ (fun i => by rcases bit G i with h|h <;> omega)
  · rw [H,← times]; exact sumLe _ _ (fun i => (z i).1)
  · rw [H,← times]; exact sumLe _ _ (fun i => (z i).2.1)
  · exact nonneg _ (fun i => (z i).2.2.1)
  · exact l
  · exact u
  · exact sumLe _ _ (fun i => (flowBounds G i).2.1)
  · have t := sumLe _ _ (flowIn G)
    rw [Graph37.plus,times] at t
    have same : sum (incoming G) = sum (outflow G) := (Graph37.swap (flow G)).symm
    rw [same] at t
    exact t
  · unfold H
    rw [← times,← times,← times,← times,← Graph37.plus,← Graph37.plus]
    exact sumLe _ _ (fun i => (z i).2.2.2.1)
  · change 432*sum (high G) + (-12)*sum (a G) + (20-H G)*sum (b G) +
      14*sum (outflow G) ≤ 2*sum e
    rw [← times,← times,← times,← times,← times,← Graph37.plus,← Graph37.plus,← Graph37.plus]
    exact sumLe _ _ (fun i => (z i).2.2.2.2)
end Deficit

namespace Config
variable {K : Type} [Field K] [IsCharP K 0] (X : Config K)

theorem deficitSum (r : K) :
    Graph37.sum (X.missingGraph r).d = 1332-X.Q r := by
  let f := fun i => X.q i r
  have eq : (X.missingGraph r).d = fun i => 0*f i + (-1)*f i + 36 := by
    funext i; rw [X.missD]; unfold f; omega
  have s : Graph37.sum f = X.Q r := rfl
  rw [eq,Graph37.linear,s]
  omega

theorem graphRates (r : K) (l : 1031 ≤ X.Q r) (u : X.Q r ≤ 1248) :
    (1332-X.Q r ≤ 270 → 7*(1332-X.Q r)+54 ≤ X.extra r) ∧
    (1332-X.Q r ≤ 250 → 7*(1332-X.Q r)+84 ≤ X.extra r) ∧
    (250 < 1332-X.Q r → 4*(1332-X.Q r)+834 ≤ X.extra r) := by
  have z (i : V) := sideNum _ _ _ _ (X.limits i r).2.1 (X.limits i r).2.2.1
    (X.limits i r).2.2.2 (X.localLoss i r) (by omega) (X.requestBound i r)
  rw [← X.deficitSum]
  apply Deficit.estimate _ (fun i => X.excess i r)
  · intro i; rw [X.missD]; have := (X.limits i r).2.2.1; omega
  · intro i; rw [X.missD]; have := (X.limits i r).2.1; omega
  · intro i; rw [X.missD]; exact (z i).1
  · intro i; rw [X.missD]; exact (z i).2
  · rw [X.deficitSum]; omega
  · rw [X.deficitSum]; omega

theorem graphCost (r : K) (l : 1062 ≤ X.Q r) (u : X.Q r ≤ 1248) :
    7*(1332-X.Q r)+54 ≤ X.extra r :=
  (X.graphRates r (by omega) u).1 (by omega)

theorem capNext (S H T : Int) (J : Nat)
    (cost : 4568760+5*T+596*H+276*(J:Int) ≤ 896*S ∧
      4568760+4*T ≤ 876*S+724*H+44*(J:Int)) (s : S ≤ 5165) :
    T ≤ 2701 := by
  by_cases k : H ≤ 75
  · omega
  by_cases j : H ≤ 76
  · by_cases i : J ≤ 1 <;> omega
  · omega

theorem gapNext (q t : Int) (s : t ≤ 2701) (g : 23*(q*(1332-q)) ≤ 2448*t) :
    q ≤ 270 ∨ 1062 ≤ q := by
  by_cases a : q ≤ 270
  · exact Or.inl a
  by_cases b : 1062 ≤ q
  · exact Or.inr b
  have := Int.mul_nonneg (show 0 ≤ q-271 by omega) (show 0 ≤ 1061-q by omega)
  grind

theorem costNext (r : K) (s : X.Q r ≤ 270 ∨ 1062 ≤ X.Q r)
    (m : X.Q r < 1332) : 9378*X.large r+(-7)*X.Q r ≤ X.extra r := by
  obtain ⟨l,u,b⟩ := X.curveExtra r
  have z : 0 ≤ X.extra r := by
    have := Int.mul_nonneg l (show 0 ≤ 1332-X.Q r by omega)
    omega
  unfold large
  rcases s with h|h
  · split <;> omega
  by_cases i : X.Q r ≤ 1248
  · have := X.graphCost r h i
    split <;> omega
  · have := X.smallCost r (by omega) m
    split <;> omega

theorem forceNext (bad : X.Counter) (sm : X.collisionCount ≤ 5165) :
    ∃ r ∈ X.palette, X.Q r=1332 := by
  have t : X.T ≤ 2701 := capNext _ _ _ _ (X.dual bad) sm
  have s (r : K) (hr : r ∈ X.palette) :=
    gapNext _ _ t (X.radiusBudgetStrong r hr)
  have := X.totalPrice 1062 (by decide) s
  have := X.necessaryBalance bad
  have n : X.heavyCount=8 := by omega
  apply Classical.byContradiction
  intro no
  have p := mono X.palette (fun r => 9378*X.large r+(-7)*X.Q r) X.extra (by
    intro r hr
    apply X.costNext r (s r hr)
    have := (X.curveExtra r).2.1
    have ne : X.Q r ≠ 1332 := fun e => no ⟨r,hr,e⟩
    omega)
  rw [linearSum _ X.large X.Q,X.qTotal] at p
  change 9378*X.heavyCount+(-7)*(2*X.collisionCount) ≤ X.T at p
  omega

theorem necessaryNext (ordinary : Ordinary37 K) (bad : X.Counter) :
    5166 ≤ X.collisionCount := by
  by_cases sm : X.collisionCount ≤ 5165
  · obtain ⟨r,_,e⟩ := X.forceNext bad sm
    have := X.noUniversal ordinary r
    omega
  · omega
#print axioms graphCost
#print axioms forceNext
#print axioms necessaryNext

theorem sharper (a : V) (r : K) (l : 26 ≤ X.q a r) :
    12*(36-X.q a r) ≤ X.excess a r ∧
    (32 ≤ X.q a r → 15*(36-X.q a r) ≤ X.excess a r) := by
  have t := (X.requestBound a r)
  have g := X.localLoss a r
  have u := (X.limits a r).2.2.1
  have v := (X.limits a r).2.2.2
  have z := Int.mul_nonneg (show 0 ≤ 36-X.q a r by omega) (show 0 ≤ X.q a r-26 by omega)
  unfold excess
  constructor
  · grind
  · intro j
    have := Int.mul_nonneg (show 0 ≤ 36-X.q a r by omega) (show 0 ≤ X.q a r-32 by omega)
    grind

theorem smallNext (r : K) (l : 1248 ≤ X.Q r) (u : X.Q r ≤ 1322) :
    7*(1332-X.Q r)+84 ≤ X.extra r := by
  have c := X.smallCost r l (by omega)
  by_cases sm : X.Q r ≤ 1296
  · omega
  by_cases h : X.fullAt r ≤ 24
  · have := X.basePrice r (by omega) h
    omega
  have hi := X.allNear r 25 (by omega) (by decide)
  have pos := X.flagPrice r 30 (fun a => (X.residue a r).2 (by have := hi a; omega))
  by_cases q : X.fullAt r ≤ 25
  · omega
  have hi1 := X.allNear r 26 (by omega) (by decide)
  have p := X.floorPrice r 12 (fun a => (X.sharper a r (hi1 a)).1)
  by_cases w : X.fullAt r ≤ 30
  · omega
  have hi2 := X.allNear r 30 (by omega) (by decide)
  have z (a : V) := X.dense a r (show 22 ≤ X.q a r by have := hi a; omega)
  have p2 := X.floorPrice r 14 (fun a => (z a).2.1 (hi2 a))
  have p3 := X.flagPrice r 32 (fun a => (z a).2.2.1 (hi2 a))
  by_cases e : X.fullAt r ≤ 31
  · omega
  have hi3 := X.allNear r 32 (by omega) (by decide)
  have p4 := X.floorPrice r 15 (fun a => (X.sharper a r (hi1 a)).2 (hi3 a))
  by_cases h32 : X.fullAt r = 32
  · omega
  have hi4 := X.allNear r 33 (by omega) (by decide)
  have p5 := X.floorPrice r 16 (by
    intro a
    have := hi4 a
    by_cases q : X.q a r=33
    · have h := X.localLoss a r
      have g := X.requestBound a r
      have t := (X.limits a r).2.2.2
      rw [q] at h g t ⊢
      have y : X.excess a r = X.loss a r + ((X.requests a r).length:Int) - 2*X.q a r := rfl
      omega
    · exact (X.pointCost a r (by omega)).2 (by omega))
  omega

theorem capEnd (S H T : Int) (J : Nat)
    (cost : 4568760+5*T+596*H+276*(J:Int) ≤ 896*S ∧
      4568760+4*T ≤ 876*S+724*H+44*(J:Int)) (s : S ≤ 5166) :
    T ≤ 2920 := by
  by_cases k : H ≤ 75
  · omega
  by_cases j : H ≤ 76
  · by_cases i : J ≤ 0 <;> omega
  · omega

theorem gapEnd (q t : Int) (s : t ≤ 2920) (g : 23*(q*(1332-q)) ≤ 2448*t) :
    q ≤ 301 ∨ 1031 ≤ q := by
  by_cases a : q ≤ 301
  · exact Or.inl a
  by_cases b : 1031 ≤ q
  · exact Or.inr b
  have := Int.mul_nonneg (show 0 ≤ q-302 by omega) (show 0 ≤ 1030-q by omega)
  grind

def sparse (r : K) : Int := if 998 ≤ X.Q r ∧ X.Q r < 1082 then 1 else 0
def sparseCount := tot X.palette X.sparse

theorem endPrices (r : K) (s : X.Q r ≤ 301 ∨ 1031 ≤ X.Q r) (u : X.Q r ≤ 1322) :
    9408*X.large r+(-7)*X.Q r ≤ 1*X.extra r+200*X.sparse r ∧
    5442*X.large r+(-4)*X.Q r ≤ 1*X.extra r+(-720)*X.sparse r := by
  obtain ⟨l,_,b⟩ := X.curveExtra r
  have z : 0 ≤ X.extra r := by
    have := Int.mul_nonneg l (show 0 ≤ 1332-X.Q r by omega)
    omega
  unfold large sparse
  rcases s with h|h
  · rw [if_neg (show ¬ 998 ≤ X.Q r by omega),if_neg (show ¬(998 ≤ X.Q r ∧ X.Q r < 1082) by omega)]
    omega
  rw [if_pos (show 998 ≤ X.Q r by omega)]
  by_cases e : X.Q r < 1082
  · have := (X.graphRates r h (by omega)).2.2 (by omega)
    rw [if_pos (show 998 ≤ X.Q r ∧ X.Q r < 1082 by omega)]
    omega
  rw [if_neg (show ¬ (998 ≤ X.Q r ∧ X.Q r < 1082) by omega)]
  by_cases j : X.Q r ≤ 1248
  · have := (X.graphRates r h j).2.1 (by omega)
    omega
  · have := X.smallNext r (by omega) u
    omega

theorem near (bad : X.Counter) (sm : X.collisionCount ≤ 5166) :
    ∃ r ∈ X.palette, 1323 ≤ X.Q r := by
  have t : X.T ≤ 2920 := capEnd _ _ _ _ (X.dual bad) sm
  have s (r : K) (hr : r ∈ X.palette) := gapEnd _ _ t (X.radiusBudgetStrong r hr)
  have := X.totalPrice 1031 (by decide) s
  have := X.necessaryBalance bad
  have n : X.heavyCount=8 := by omega
  apply Classical.byContradiction
  intro no
  have p (r : K) (hr : r ∈ X.palette) := X.endPrices r (s r hr) (by
    apply Int.le_of_not_gt; intro i; exact no ⟨r,hr,by omega⟩)
  have left : 9408*X.heavyCount+(-7)*(2*X.collisionCount) ≤ 1*X.T+200*X.sparseCount := by
    unfold heavyCount T sparseCount
    rw [← X.qTotal,← linearSum,← linearSum]
    exact mono _ _ _ (fun r hr => (p r hr).1)
  have right : 5442*X.heavyCount+(-4)*(2*X.collisionCount) ≤ 1*X.T+(-720)*X.sparseCount := by
    unfold heavyCount T sparseCount
    rw [← X.qTotal,← linearSum,← linearSum]
    exact mono _ _ _ (fun r hr => (p r hr).2)
  by_cases k : X.sparseCount ≤ 0 <;> omega
#print axioms near

def repeatedSides (r : K) := tot all (fun i => tot all (fun j =>
  if i<j then (X.repeated r).edge i j else 0))

theorem twiceSides (r : K) : X.Q r = 2*X.repeatedSides r := by
  let f := fun i j => if i<j then (X.repeated r).edge i j else 0
  have row (i : V) : X.q i r = 1*tot all (f i)+1*tot all (fun j => f j i) := by
    rw [← X.repDegree,← linearSum]
    apply Fan.equalSum
    intro j _
    by_cases h : i=j
    · subst j; simp [f,Graph37.Graph.loopless]
    · unfold f
      rw [(X.repeated r).symm j i]
      split <;> split <;> grind
  unfold Q
  rw [Fan.equalSum all _ _ (fun i _ => row i),
    linearSum _ (fun i => tot all (f i)) (fun i => tot all (fun j => f j i)),← exchange all all f]
  change 1*X.repeatedSides r+1*X.repeatedSides r=_
  omega

def threeSum (f : V → V → V → Int) :=
  Graph37.sum (fun i => Graph37.sum (fun j => Graph37.sum (f i j)))
theorem rotateSum (f : V → V → V → Int) :
    threeSum (fun i j k => f j k i) = threeSum f := by
  unfold threeSum
  rw [Graph37.swap (fun i j => Graph37.sum (fun k => f j k i))]
  apply congrArg Graph37.sum
  funext j
  exact Graph37.swap (fun i k => f j k i)

theorem plusThree (f g : V → V → V → Int) :
    threeSum (fun i j k => f i j k + g i j k) = threeSum f + threeSum g := by
  unfold threeSum
  simp only [Graph37.plus]

theorem triangleFactor (r : K) :
    ∃ n : Int, tot all (fun a => tot all (X.degree a r)) = 3*n := by
  let f := fun a b c => if a<b ∧ a<c then X.E a r b c else 0
  let g := fun a b c => f b c a
  let k := fun a b c => f c a b
  have eq (a b c : V) : X.E a r b c = f a b c + g a b c + k a b c := by
    unfold k g f E
    by_cases t : X.tri a b c r
    · have ij := ((X.spec _ _ _ _).mp t).1
      unfold good at ij
      have u := X.rotate t
      have v := X.rotate u
      simp only [t,u,v,if_true]
      split <;> split <;> split <;> grind
    · have u : ¬ X.tri b c a r := fun h => t (X.rotate (X.rotate h))
      have v : ¬ X.tri c a b r := fun h => t (X.rotate h)
      simp [t,u,v]
  refine ⟨threeSum f,?_⟩
  have h : tot all (fun a => tot all (X.degree a r)) =
      threeSum (fun a b c => (f a b c + g a b c) + k a b c) := by
    apply Fan.equalSum
    intro a _
    apply Fan.equalSum
    intro b _
    rw [X.fullDeg]
    apply Fan.equalSum
    exact fun c _ => eq a b c
  have i : threeSum g = threeSum f := rotateSum f
  have j : threeSum k = threeSum g := rotateSum g
  rw [h,plusThree (fun a b c => f a b c + g a b c) k,plusThree f g,j,i]
  omega

def singlesAt (a : V) (r : K) := num (ns a) (fun b => X.degree a r b=1)

theorem rowCountOne (a : V) (r : K) :
    2*X.m a r = X.singlesAt a r + 2*X.q a r ∧ X.singlesAt a r + X.q a r ≤ 36 := by
  obtain ⟨z,t,h⟩ := bin (ns a) (X.degree a r) (fun i _ => X.cap a i r)
  rw [len] at h
  rw [X.handshake]
  refine ⟨z,?_⟩
  unfold singlesAt q num
  unfold num at *
  omega

theorem singleDefect {a b : V} {r : K} (h : X.degree a r b=1) :
    2 ≤ X.singlesAt a r ∧ X.q a r ≤ 34 := by
  have ne : b ≠ a := by rintro rfl; rw [X.chordSelf] at h; contradiction
  have m : b ∈ (ns a).filter (testP (fun i => X.degree a r i=1)) :=
    List.mem_filter.mpr ⟨(mem _ _).mpr ne,by simp [testP,h]⟩
  have p : 0 < X.singlesAt a r := Int.ofNat_lt.mpr (List.length_pos_of_mem m)
  have := X.rowCountOne a r
  omega

theorem singlesForce {a b : V} {r : K} (h : X.degree a r b=1) :
    X.Q r ≤ 1326 := by
  let ys := (ns a).filter (testP (fun i => X.degree a r i=1))
  have sz : (2:Int) ≤ ys.length := (X.singleDefect h).1
  have n : ys.Nodup := (nd a).sublist List.filter_sublist
  obtain ⟨i,j,m,p,ij⟩ : ∃ i j, i ∈ ys ∧ j ∈ ys ∧ i ≠ j := by
    generalize ys = zs at sz n ⊢
    match zs with
    | [] | [_] => simp at sz
    | i::j::l => exact ⟨i,j,by simp,by simp,fun e => (List.nodup_cons.mp n).1 (by simp [e])⟩
  have other (k : V) (w : k ∈ ys) : k ≠ a ∧ X.q k r ≤ 34 := by
    have d := (List.mem_filter.mp w).2
    simp only [testP,decide_eq_true_eq] at d
    rw [X.chordSym] at d
    exact ⟨(mem _ _).mp (List.mem_filter.mp w).1,(X.singleDefect d).2⟩
  have ii := other i m
  have jj := other j p
  have aa := (X.singleDefect h).2
  let f := fun v k : V => if v=k then (1:Int) else 0
  have one (v : V) : Graph37.sum (f v) = 1 := by
    change tot all (f v) = 1
    rw [← single all (List.nodup_finRange _) v (List.mem_finRange _)]
    apply Fan.equalSum
    intro k _; unfold f; split <;> grind
  have t := boundedSum all (fun k => 1*X.q k r+2*(f a k+f i k+f j k)) 36 (by
    intro k
    have := (X.limits k r).2.2.1
    unfold f
    split <;> split <;> split <;> grind)
  have w : tot all (fun k => f a k+f i k+f j k) = 3 := by
    change Graph37.sum (fun k => f a k+f i k+f j k) = 3
    rw [Graph37.plus,Graph37.plus,one,one,one]; decide
  rw [linearSum all (fun k => X.q k r) (fun k => f a k+f i k+f j k),w,
    show all.length=37 from List.length_finRange] at t
  change 1*X.Q r+2*3 ≤ 36*((37:Nat):Int) at t
  omega

theorem atLeastThreeMissing (ordinary : Ordinary37 K) (r : K) :
    X.repeatedSides r ≤ 663 := by
  have u := X.noUniversal ordinary r
  have d := X.twiceSides r
  by_cases sm : X.Q r ≤ 1326
  · omega
  have row (a : V) : tot all (X.degree a r) = 2*X.q a r := by
    have eq : X.degree a r = fun b => 2*(X.repeated r).edge a b := by
      funext b
      have n : X.degree a r b ≠ 1 := fun e => sm (X.singlesForce e)
      have := X.cap a b r
      simp only [repeated]
      split <;> omega
    rw [eq,scale]
    exact congrArg (fun z : Int => 2*z) (X.repDegree a r)
  obtain ⟨n,h⟩ := X.triangleFactor r
  rw [Fan.equalSum all _ (fun a => 2*X.q a r) (fun a _ => row a),scale] at h
  change 2*X.Q r=3*n at h
  omega

theorem endpointSides (ordinary : Ordinary37 K) (bad : X.Counter) (sm : X.collisionCount ≤ 5166) :
    ∃ r ∈ X.palette, X.repeatedSides r = 662 ∨ X.repeatedSides r = 663 := by
  obtain ⟨r,m,h⟩ := X.near bad sm
  have := X.atLeastThreeMissing ordinary r
  have := X.twiceSides r
  exact ⟨r,m,by omega⟩

theorem rainbowNext (ordinary : Ordinary37 K) (small : X.collisionCount ≤ 5165) :
    ∃ ys : List V, ys.Nodup ∧ ys.length=5 ∧ ¬X.witness ys := by
  apply Classical.byContradiction
  intro n
  have bad : X.Counter := by
    intro ys nd sz
    exact Classical.byContradiction (fun h => n ⟨ys,nd,sz,h⟩)
  have := X.necessaryNext ordinary bad
  omega

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem unitBound (root : ∀ t : K, 0 < t → ∃ s, s*s=t) (unit : Unit37 K) :
    (∀ r, X.repeatedSides r ≤ 663) ∧
    (X.Counter → 5166 ≤ X.collisionCount) ∧
    (X.Counter → X.collisionCount ≤ 5166 →
      ∃ r ∈ X.palette, X.repeatedSides r = 662 ∨ X.repeatedSides r = 663) ∧
    (X.collisionCount ≤ 5165 → ∃ ys : List V, ys.Nodup ∧ ys.length=5 ∧ ¬X.witness ys) := by
  have h := unitToOrdinary root unit
  exact ⟨X.atLeastThreeMissing h,X.necessaryNext h,X.endpointSides h,X.rainbowNext h⟩
#print axioms atLeastThreeMissing
#print axioms endpointSides
#print axioms unitBound
end Config
end
end Sites827
namespace Sites827
open HullLoss827 LinkSlots Plane827
noncomputable section
open Classical Lean.Grind
set_option maxHeartbeats 3000000
namespace Config
variable {K : Type} [Field K] [IsCharP K 0] (X : Config K)

def totalSingles (r : K) := tot all (fun a => X.singlesAt a r)
def totalLinks (r : K) := tot all (fun a => X.m a r)

theorem oneStats (r : K) :
    X.totalSingles r + X.Q r ≤ 1332 ∧
    2*X.totalLinks r = X.totalSingles r + 2*X.Q r ∧
    ∃ k : Int, 2*X.totalLinks r = 3*k := by
  have t := boundedSum all (fun a => 1*X.singlesAt a r+1*X.q a r) 36 (by
    intro a; simp only [Int.one_mul]; exact (X.rowCountOne a r).2)
  rw [linearSum _ (fun a => X.singlesAt a r) (fun a => X.q a r),
    show all.length=37 from List.length_finRange,Int.one_mul,Int.one_mul] at t
  refine ⟨t,?_,?_⟩
  · have eq := Fan.equalSum all (fun a => 2*X.m a r)
      (fun a => 1*X.singlesAt a r+2*X.q a r) (by
        intro a _; rw [Int.one_mul]; exact (X.rowCountOne a r).1)
    rw [scale,linearSum _ (fun a => X.singlesAt a r) (fun a => X.q a r),Int.one_mul] at eq
    exact eq
  · obtain ⟨k,h⟩ := X.triangleFactor r
    have row (a : V) : tot all (X.degree a r) = 2*X.m a r := by
      have z (xs : List V) : tot (xs.erase a) (X.degree a r) = tot xs (X.degree a r) := by
        induction xs with
        | nil => rfl
        | cons i xs ih =>
          by_cases e : i=a
          · subst i; simp [tot,X.chordSelf]
          · simp [tot,e] at *; grind
      rw [X.handshake,ns,z]
    rw [Fan.equalSum all _ _ (fun a _ => row a),scale] at h
    exact ⟨k,h⟩

omit [IsCharP K 0] in
theorem singleNonneg (a : V) (r : K) : 0 ≤ X.singlesAt a r := Int.natCast_nonneg _

omit [IsCharP K 0] in
theorem noSingles (r : K) (none : ∀ a b, X.degree a r b ≠ 1) :
    X.totalSingles r = 0 := by
  have h (xs : List V) : tot xs (fun a => X.singlesAt a r)=0 := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      have eq : X.singlesAt a r=0 := by
        unfold singlesAt num
        rw [List.filter_eq_nil_iff.mpr (by intro i _; simp [none a i])]
        rfl
      simp only [tot,List.map_cons,List.sum_cons,eq,Int.zero_add] at *
      exact ih
  exact h all
theorem singlesSix {a b : V} {r : K} (h : X.degree a r b=1) :
    6 ≤ X.totalSingles r := by
  let ys := (ns a).filter (testP (fun i => X.degree a r i=1))
  have sz : (2:Int) ≤ ys.length := (X.singleDefect h).1
  have n : ys.Nodup := (nd a).sublist List.filter_sublist
  obtain ⟨i,j,m,p,ij⟩ : ∃ i j, i ∈ ys ∧ j ∈ ys ∧ i ≠ j := by
    generalize ys = zs at sz n ⊢
    match zs with
    | [] | [_] => simp at sz
    | i::j::l => exact ⟨i,j,by simp,by simp,fun e => (List.nodup_cons.mp n).1 (by simp [e])⟩
  have other (k : V) (w : k ∈ ys) : k ≠ a ∧ 2 ≤ X.singlesAt k r := by
    have d := (List.mem_filter.mp w).2
    simp only [testP,decide_eq_true_eq] at d
    rw [X.chordSym] at d
    exact ⟨(mem _ _).mp (List.mem_filter.mp w).1,(X.singleDefect d).1⟩
  have ii := other i m
  have jj := other j p
  have aa := (X.singleDefect h).1
  let f := fun v k : V => if v=k then (1:Int) else 0
  have one (v : V) : Graph37.sum (f v) = 1 := by
    change tot all (f v) = 1
    rw [← single all (List.nodup_finRange _) v (List.mem_finRange _)]
    apply Fan.equalSum
    intro k _; unfold f; split <;> grind
  have t := boundedSum all (fun k => (-1)*X.singlesAt k r+2*(f a k+f i k+f j k)) 0 (by
    intro k
    have := X.singleNonneg k r
    unfold f
    split <;> split <;> split <;> grind)
  have w : tot all (fun k => f a k+f i k+f j k) = 3 := by
    change Graph37.sum (fun k => f a k+f i k+f j k) = 3
    rw [Graph37.plus,Graph37.plus,one,one,one]; decide
  rw [linearSum all (fun k => X.singlesAt k r) (fun k => f a k+f i k+f j k),w,
    show all.length=37 from List.length_finRange] at t
  change (-1)*X.totalSingles r+2*3 ≤ 0*((37:Nat):Int) at t
  omega

theorem dichotomy (r : K) : X.totalSingles r=0 ∨ 6 ≤ X.totalSingles r := by
  by_cases e : ∃ a b, X.degree a r b=1
  · obtain ⟨a,b,h⟩ := e
    exact Or.inr (X.singlesSix h)
  · exact Or.inl (X.noSingles r (fun a b h => e ⟨a,b,h⟩))

theorem notFour (r : K) : X.repeatedSides r ≠ 662 := by
  have d := X.twiceSides r
  have t := X.dichotomy r
  obtain ⟨u,v,k,e⟩ := X.oneStats r
  omega

theorem endpointExact (ordinary : Ordinary37 K) (bad : X.Counter)
    (sm : X.collisionCount ≤ 5166) : ∃ r ∈ X.palette, X.repeatedSides r=663 := by
  obtain ⟨r,m,h⟩ := X.endpointSides ordinary bad sm
  exact ⟨r,m,h.resolve_left (X.notFour r)⟩
#print axioms notFour
#print axioms endpointExact
end Config
namespace Deficit
open Graph37
variable (G : Graph)
theorem finishFine (h x y c t : Int) (hn : 0 ≤ h) (xs : 14*h ≤ x) (xu : x ≤ 36*h)
    (yn : 0 ≤ y) (l : 84 ≤ x+y) (u : x+y ≤ 301)
    (cy : c ≤ y) (xc : x ≤ (h-1)*h+c)
    (s : 432*h+(-12)*x+20*y ≤ 2*t)
    (w : 432*h+(-12)*x+(20-h)*y+14*c ≤ 2*t) :
    (x+y ≤ 270 → 7*(x+y)+54 ≤ t) ∧ (x+y ≤ 250 → 7*(x+y)+102 ≤ t) ∧
    (250 < x+y → 4*(x+y)+864 ≤ t) := by
  have splitH : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 ∨ h=7 ∨ h=8 ∨ h=9 ∨
      h=10 ∨ h=11 ∨ h=12 ∨ h=13 ∨ h=14 ∨ h=15 ∨ h=16 ∨ h=17 ∨ h=18 ∨ h=19 ∨ h=20 ∨ h=21 := by omega
  rcases splitH with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst_vars <;> omega

theorem estimateFine (e : V → Int) (lo : ∀ i, 0 ≤ G.d i) (hi : ∀ i, G.d i ≤ 36)
    (p : ∀ i, 14 ≤ G.d i → 6*(36-G.d i) ≤ e i)
    (q : ∀ i, G.d i < 14 → (34-G.d i)*G.d i ≤ 2*e i)
    (l : 84 ≤ sum G.d) (u : sum G.d ≤ 301) :
    (sum G.d ≤ 270 → 7*sum G.d+54 ≤ sum e) ∧ (sum G.d ≤ 250 → 7*sum G.d+102 ≤ sum e) ∧
    (250 < sum G.d → 4*sum G.d+864 ≤ sum e) := by
  have eq : sum G.d = sum (a G)+sum (b G) := by
    rw [← Graph37.plus]
    apply congrArg sum
    funext i; unfold a b; grind
  have z (i : V) := scalar _ _ _ _ (lo i) (hi i) (p i) (q i)
    (flowBounds G i).1 (flowBounds G i).2.2 (flowBounds G i).2.1
  rw [eq] at l u ⊢
  apply finishFine (H G) _ _ (sum (outflow G))
  · exact nonneg _ (fun i => by rcases bit G i with h|h <;> omega)
  · rw [H,← times]; exact sumLe _ _ (fun i => (z i).1)
  · rw [H,← times]; exact sumLe _ _ (fun i => (z i).2.1)
  · exact nonneg _ (fun i => (z i).2.2.1)
  · exact l
  · exact u
  · exact sumLe _ _ (fun i => (flowBounds G i).2.1)
  · have t := sumLe _ _ (flowIn G)
    rw [Graph37.plus,times] at t
    have same : sum (incoming G) = sum (outflow G) := (Graph37.swap (flow G)).symm
    rw [same] at t
    exact t
  · unfold H
    rw [← times,← times,← times,← times,← Graph37.plus,← Graph37.plus]
    exact sumLe _ _ (fun i => (z i).2.2.2.1)
  · change 432*sum (high G) + (-12)*sum (a G) + (20-H G)*sum (b G) +
      14*sum (outflow G) ≤ 2*sum e
    rw [← times,← times,← times,← times,← times,← Graph37.plus,← Graph37.plus,← Graph37.plus]
    exact sumLe _ _ (fun i => (z i).2.2.2.2)
end Deficit

namespace Config
variable {K : Type} [Field K] [IsCharP K 0] (X : Config K)

theorem graphFine (r : K) (l : 1031 ≤ X.Q r) (u : X.Q r ≤ 1248) :
    (1332-X.Q r ≤ 270 → 7*(1332-X.Q r)+54 ≤ X.extra r) ∧
    (1332-X.Q r ≤ 250 → 7*(1332-X.Q r)+102 ≤ X.extra r) ∧
    (250 < 1332-X.Q r → 4*(1332-X.Q r)+864 ≤ X.extra r) := by
  have z (i : V) := sideNum _ _ _ _ (X.limits i r).2.1 (X.limits i r).2.2.1
    (X.limits i r).2.2.2 (X.localLoss i r) (by omega) (X.requestBound i r)
  rw [← X.deficitSum]
  apply Deficit.estimateFine _ (fun i => X.excess i r)
  · intro i; rw [X.missD]; have := (X.limits i r).2.2.1; omega
  · intro i; rw [X.missD]; have := (X.limits i r).2.1; omega
  · intro i; rw [X.missD]; exact (z i).1
  · intro i; rw [X.missD]; exact (z i).2
  · rw [X.deficitSum]; omega
  · rw [X.deficitSum]; omega

theorem deficitNum (q m p w s : Int) (qm : q ≤ m) (q0 : 26 ≤ q) (q1 : q ≤ 36)
    (b : 2*m ≤ 36+q) (c : p+2*q ≤ m*(m-1)) (t : 4*q ≤ w+2*m) (hs : 2*m=s+2*q) :
    let e := 34*m+32*q-2*p+w-2*q
    52*(36-q)-40*s ≤ e ∧ (28 ≤ q → 13*(36-q) ≤ e) ∧
    (31 ≤ q → q<36 → 14*(36-q)+4 ≤ e) ∧ (33 ≤ q → 16*(36-q) ≤ e) := by
  dsimp only
  have sq := Int.mul_nonneg (show 0 ≤ m-q by omega) (show 0 ≤ 36+q-2*m by omega)
  have hc := Int.mul_nonneg (show 0 ≤ 36+q-2*m by omega) (show 0 ≤ 2*m+q+2 by omega)
  have c1 := Int.mul_nonneg (show 0 ≤ 36-q by omega) (show 0 ≤ q-26 by omega)
  refine ⟨?_,?_,?_,?_⟩
  · have := Int.mul_nonneg (show 0 ≤ 36+q-2*m by omega) (show 0 ≤ 2*m+q-78 by omega)
    grind
  · intro l
    have := Int.mul_nonneg (show 0 ≤ 36-q by omega) (show 0 ≤ q-28 by omega)
    grind
  · intro h l
    by_cases v : q=31 ∨ q=35
    · have hh : m=31 ∨ m=32 ∨ m=33 ∨ m=34 ∨ m=35 := by omega
      rcases hh with hh|hh|hh|hh|hh <;> subst m <;> omega
    · have := Int.mul_nonneg (show 0 ≤ 34-q by omega) (show 0 ≤ q-32 by omega)
      grind
  · intro h
    by_cases v : q=33
    · subst q; have hh : m=31 ∨ m=32 ∨ m=33 ∨ m=34 ∨ m=35 := by omega
      rcases hh with hh|hh|hh|hh|hh <;> subst m <;> omega
    · have := Int.mul_nonneg (show 0 ≤ 36-q by omega) (show 0 ≤ q-34 by omega)
      grind

theorem localFine (a : V) (r : K) (l : 26 ≤ X.q a r) :
    52*(36-X.q a r)-40*X.singlesAt a r ≤ X.excess a r ∧
    (28 ≤ X.q a r → 13*(36-X.q a r) ≤ X.excess a r) ∧
    (31 ≤ X.q a r → X.q a r<36 → 14*(36-X.q a r)+4 ≤ X.excess a r) ∧
    (33 ≤ X.q a r → 16*(36-X.q a r) ≤ X.excess a r) := by
  obtain ⟨_,_,q1,b⟩ := X.limits a r
  have t := (X.rowCountOne a r).1
  have n := X.singleNonneg a r
  exact deficitNum _ _ _ _ _ (by omega) l q1 b (X.poolBound a r) (X.requestBound a r) t

theorem singleCharge (r : K) (h : 26 ≤ X.fullAt r) :
    52*(1332-X.Q r)-40*X.totalSingles r ≤ X.extra r := by
  have t := sumFloor (fun a => 52*X.q a r+40*X.singlesAt a r) (fun a => X.excess a r)
    1 1872 (by
      intro a
      have := (X.localFine a r (X.allNear r 26 h (by decide) a)).1
      omega)
  rw [linearSum _ (fun a => X.q a r) (fun a => X.singlesAt a r)] at t
  change 37*1872-1*(52*X.Q r+40*X.totalSingles r) ≤ X.extra r at t
  omega

theorem regularCharge (r : K) (h : 31 ≤ X.fullAt r) :
    14*(1332-X.Q r)+4*(37-X.fullAt r) ≤ X.extra r := by
  have t := sumFloor (fun a => 14*X.q a r+4*X.fullFlag a r) (fun a => X.excess a r)
    1 508 (by
      intro a
      have l := X.allNear r 31 h (by decide) a
      have := (X.localFine a r (by omega)).2.2.1 l
      have := (X.limits a r).2.2.1
      have := (X.residue a r).1
      unfold fullFlag
      split <;> omega)
  rw [linearSum _ (fun a => X.q a r) (fun a => X.fullFlag a r)] at t
  change 37*508-1*(14*X.Q r+4*X.fullAt r) ≤ X.extra r at t
  omega

def exceptional (r : K) : Prop := X.Q r=1326 ∧ X.totalSingles r=6
def exc (r : K) : Int := if X.exceptional r then 1 else 0

theorem smallFine (r : K) (l : 1248 ≤ X.Q r) (u : X.Q r ≤ 1326) (ne : ¬X.exceptional r) :
    7*(1332-X.Q r)+102 ≤ X.extra r ∧ 4*(1332-X.Q r)+138 ≤ X.extra r := by
  have c := X.smallCost r l (by omega)
  by_cases sm : X.Q r ≤ 1278
  · omega
  by_cases h : X.fullAt r ≤ 12
  · by_cases ex : ∃ a, X.q a r=36
    · obtain ⟨a,ha⟩ := ex
      have := X.flagPrice r 30 (fun i => (X.residue i r).2 (X.reaches ha i))
      omega
    · have t := mono all (fun i => 15*X.q i r) (fun i => 16*X.excess i r) (by
        intro i _
        have d := X.density i r
        rw [fullFlag,if_neg (show X.q i r ≠ 36 from fun e => ex ⟨i,e⟩)] at d
        omega)
      rw [scale,scale] at t
      change 15*X.Q r ≤ 16*X.extra r at t
      omega
  have mid := X.midSize r (by omega)
  by_cases h2 : X.fullAt r ≤ 21
  · omega
  have hi := X.allNear r 22 (by omega) (by decide)
  have pos := X.flagPrice r 30 (fun a => (X.residue a r).2 (by have := hi a; omega))
  have p := X.floorPrice r 10 (fun a => (X.dense a r (hi a)).1)
  by_cases h3 : X.fullAt r ≤ 25
  · omega
  have hi1 := X.allNear r 26 (by omega) (by decide)
  have single := X.singleCharge r (by omega)
  by_cases tiny : 1321 ≤ X.Q r
  · obtain ⟨b,e,k,f⟩ := X.oneStats r
    have := X.twiceSides r
    have := X.notFour r
    have := X.dichotomy r
    unfold exceptional at ne
    omega
  have p1 := X.floorPrice r 12 (fun a => (X.sharper a r (hi1 a)).1)
  by_cases h4 : X.fullAt r ≤ 27
  · omega
  have hi2 := X.allNear r 28 (by omega) (by decide)
  have p2 := X.floorPrice r 13 (fun a => (X.localFine a r (hi1 a)).2.1 (hi2 a))
  by_cases h5 : X.fullAt r ≤ 29
  · omega
  have hi3 := X.allNear r 30 (by omega) (by decide)
  have p3 := X.floorPrice r 14 (fun a => (X.dense a r (hi a)).2.1 (hi3 a))
  have p4 := X.flagPrice r 32 (fun a => (X.dense a r (hi a)).2.2.1 (hi3 a))
  by_cases h6 : X.fullAt r ≤ 30
  · omega
  have rg := X.regularCharge r (by omega)
  by_cases h7 : X.fullAt r ≤ 32
  · omega
  have hi4 := X.allNear r 33 (by omega) (by decide)
  have p5 := X.floorPrice r 16 (fun a => (X.localFine a r (hi1 a)).2.2.2 (hi4 a))
  omega

theorem pricesFine (r : K) (s : X.Q r ≤ 301 ∨ 1031 ≤ X.Q r) (u : X.Q r ≤ 1326) :
    9426*X.large r+(-7)*X.Q r ≤ 1*(1*X.extra r+200*X.sparse r)+48*X.exc r ∧
    5466*X.large r+(-4)*X.Q r ≤ 1*(1*X.extra r+(-726)*X.sparse r)+66*X.exc r := by
  obtain ⟨l,_,b⟩ := X.curveExtra r
  have z : 0 ≤ X.extra r := by
    have := Int.mul_nonneg l (show 0 ≤ 1332-X.Q r by omega)
    omega
  have pos : 0 ≤ X.exc r := by unfold exc; split <;> decide
  unfold large sparse
  rcases s with h|h
  · rw [if_neg (show ¬ 998 ≤ X.Q r by omega),if_neg (show ¬(998 ≤ X.Q r ∧ X.Q r < 1082) by omega)]
    omega
  rw [if_pos (show 998 ≤ X.Q r by omega)]
  by_cases e : X.Q r < 1082
  · have := (X.graphFine r h (by omega)).2.2 (by omega)
    rw [if_pos (show 998 ≤ X.Q r ∧ X.Q r < 1082 by omega)]
    omega
  rw [if_neg (show ¬ (998 ≤ X.Q r ∧ X.Q r < 1082) by omega)]
  by_cases j : X.Q r ≤ 1248
  · have := (X.graphFine r h j).2.1 (by omega)
    omega
  by_cases v : X.exceptional r
  · have := v.1
    have := X.smallCost r (by omega) (by omega)
    rw [exc,if_pos v]
    omega
  · have := X.smallFine r (by omega) u v
    omega

def exceptionalCount := tot X.palette X.exc
theorem fourRadii (ordinary : Ordinary37 K) (bad : X.Counter) (sm : X.collisionCount ≤ 5166) :
    4 ≤ X.exceptionalCount := by
  have t : X.T ≤ 2920 := capEnd _ _ _ _ (X.dual bad) sm
  have s (r : K) (hr : r ∈ X.palette) := gapEnd _ _ t (X.radiusBudgetStrong r hr)
  have := X.totalPrice 1031 (by decide) s
  have := X.necessaryBalance bad
  have n : X.heavyCount=8 := by omega
  have p (r : K) (hr : r ∈ X.palette) := X.pricesFine r (s r hr) (by
    have := X.atLeastThreeMissing ordinary r
    have := X.twiceSides r
    omega)
  have left : 9426*X.heavyCount+(-7)*(2*X.collisionCount) ≤
      1*(1*X.T+200*X.sparseCount)+48*X.exceptionalCount := by
    unfold heavyCount T sparseCount exceptionalCount
    rw [← X.qTotal,← linearSum,← linearSum X.palette X.extra X.sparse,← linearSum]
    exact mono _ _ _ (fun r hr => (p r hr).1)
  have right : 5466*X.heavyCount+(-4)*(2*X.collisionCount) ≤
      1*(1*X.T+(-726)*X.sparseCount)+66*X.exceptionalCount := by
    unfold heavyCount T sparseCount exceptionalCount
    rw [← X.qTotal,← linearSum,← linearSum X.palette X.extra X.sparse,← linearSum]
    exact mono _ _ _ (fun r hr => (p r hr).2)
  by_cases k : X.sparseCount ≤ 0 <;> omega
#print axioms fourRadii

theorem equalRows (f g : V → Int) (le : ∀ i, f i ≤ g i)
    (eq : Graph37.sum f=Graph37.sum g) (i : V) : f i=g i := by
  by_cases h : f i=g i
  · exact h
  have t := Deficit.sumLe f (fun j => if i=j then g j-1 else g j) (by
    intro j
    split
    · subst j; have := le i; omega
    · exact le j)
  rw [Graph37.diag] at t
  omega

theorem singlePair {a b : V} {r : K} (h : X.degree a r b=1) :
    ∃ i j, i ≠ a ∧ j ≠ a ∧ i ≠ j ∧ X.degree a r i=1 ∧ X.degree a r j=1 := by
  let ys := (ns a).filter (testP (fun i => X.degree a r i=1))
  have sz : (2:Int) ≤ ys.length := (X.singleDefect h).1
  have n : ys.Nodup := (nd a).sublist List.filter_sublist
  have link (k : V) (w : k ∈ ys) : k ≠ a ∧ X.degree a r k=1 := by
    have d := (List.mem_filter.mp w).2
    simp only [testP,decide_eq_true_eq] at d
    exact ⟨(mem _ _).mp (List.mem_filter.mp w).1,d⟩
  generalize ys = zs at sz n link
  match zs with
  | [] | [_] => simp at sz
  | i::j::l =>
    have u := link i (by simp)
    have v := link j (by simp)
    exact ⟨i,j,u.1,v.1,fun e => (List.nodup_cons.mp n).1 (by simp [e]),u.2,v.2⟩

def trianglePattern (r : K) :=
  ∃ a b c, [a,b,c].Nodup ∧ ∀ i j : V, i ≠ j →
    X.degree i r j = if i ∈ [a,b,c] ∧ j ∈ [a,b,c] then 1 else 2

theorem pattern {r : K} (ex : X.exceptional r) : X.trianglePattern r := by
  obtain ⟨q,s⟩ := ex
  have hit : ∃ a b, X.degree a r b=1 := by
    apply Classical.byContradiction
    intro n
    have := X.noSingles r (fun a b e => n ⟨a,b,e⟩)
    omega
  obtain ⟨a,x,h⟩ := hit
  obtain ⟨b,c,ba,ca,bc,ab,ac⟩ := X.singlePair h
  have aa := (X.singleDefect h).2
  rw [X.chordSym] at ab ac
  have bb := (X.singleDefect ab).2
  have cc := (X.singleDefect ac).2
  let f := fun v k : V => if v=k then (1:Int) else 0
  have one (v : V) : Graph37.sum (f v) = 1 := by
    change tot all (f v) = 1
    rw [← single all (List.nodup_finRange _) v (List.mem_finRange _)]
    apply Fan.equalSum
    intro k _; unfold f; split <;> grind
  let g := fun k => (-2)*(f a k+f b k+f c k)+0*f a k+36
  have val : Graph37.sum g = 1326 := by
    unfold g
    rw [Graph37.linear,Graph37.plus,Graph37.plus,one,one,one]
    decide
  have bound (k : V) : X.q k r ≤ g k := by
    have := (X.limits k r).2.2.1
    unfold g f
    split <;> split <;> split <;> grind
  have row := equalRows (fun k => X.q k r) g bound (q.trans val.symm)
  have ext (i j : V) (ij : i ≠ j) (no : i ∉ [a,b,c]) : X.degree i r j=2 := by
    apply X.fullSpoke _ j ij.symm
    rw [row]
    simp at no
    unfold g f
    split <;> split <;> split <;> grind
  have mem1 (i j : V) (ij : i ≠ j) (t : X.degree i r j=1) : j ∈ [a,b,c] := by
    apply Classical.byContradiction
    intro no
    rw [X.chordSym,ext j i ij.symm no] at t
    contradiction
  obtain ⟨i,j,ib,jb,ij,u,v⟩ := X.singlePair ab
  have mi := mem1 b i ib.symm u
  have mj := mem1 b j jb.symm v
  have bz : X.degree b r c=1 := by
    simp at mi mj
    grind
  refine ⟨a,b,c,by simp [List.nodup_cons]; grind,?_⟩
  intro d e de
  split
  next inBoth =>
    have za := (X.chordSym b a r).symm.trans ab
    have zb := (X.chordSym c a r).symm.trans ac
    have zc := (X.chordSym b c r).symm.trans bz
    simp at inBoth
    grind
  next n =>
    by_cases p : d ∈ [a,b,c]
    · rw [X.chordSym]
      exact ext e d de.symm (fun t => n ⟨p,t⟩)
    · exact ext d e de p

theorem fourPatterns (ordinary : Ordinary37 K) (bad : X.Counter) (sm : X.collisionCount ≤ 5166) :
    ∃ rs : List K, rs.Nodup ∧ 4 ≤ rs.length ∧ ∀ r ∈ rs, X.trianglePattern r := by
  let rs := X.palette.filter (testP X.exceptional)
  have size : (rs.length:Int) = X.exceptionalCount :=
    numTot _ X.exceptional
  have n := X.fourRadii ordinary bad sm
  refine ⟨rs,(X.paletteSpec 0 0 0).1.sublist List.filter_sublist,by omega,?_⟩
  intro r hr
  exact X.pattern (of_decide_eq_true (List.mem_filter.mp hr).2)

def ordinaryAt (r : K) (i j : V) (x : Pt K) :=
  d (X.pt i) x=r ∧ d (X.pt j) x=r ∧ ∀ k, d (X.pt k) x=r → k=i ∨ k=j

theorem oneWitness {a b : V} {r : K} (h : X.degree a r b=1) :
    ∃ c u, good a b c ∧ on3 (X.pt a) (X.pt b) (X.pt c) u r := by
  have sz := X.cardinal a b r
  have m : (X.complete a b r).length > 0 := by omega
  obtain ⟨c,hc⟩ := List.exists_mem_of_length_pos m
  have t := (X.belongs _ _ _ _).mp hc
  obtain ⟨u,hu⟩ := t.2.2.2.2.2.2
  exact ⟨c,u,((X.spec _ _ _ _).mp t).1,hu⟩

theorem oneOrdinary {a b : V} {r : K} (h : X.degree a r b=1)
    (strict : d (X.pt a) (X.pt b) ≠ 4*r) :
    ∃ v, X.ordinaryAt r a b v ∧ ∀ w, X.ordinaryAt r a b w → w=v := by
  obtain ⟨c,u,g,p⟩ := X.oneWitness h
  let v : Pt K := ((X.pt a).1+(X.pt b).1-u.1,(X.pt a).2+(X.pt b).2-u.2)
  have av : d (X.pt a) v=r := by
    have := p.2.1
    unfold d at *
    simp only [v]; grind
  have bv : d (X.pt b) v=r := by
    have := p.1
    unfold d at *
    simp only [v]; grind
  have ne : u ≠ v := by
    intro eq
    have x := congrArg Prod.fst eq
    have y := congrArg Prod.snd eq
    have := p.1
    simp only [v] at x y
    unfold d at *
    grind
  refine ⟨v,⟨av,bv,?_⟩,?_⟩
  · intro k hk
    by_cases i : k=a
    · exact Or.inl i
    by_cases j : k=b
    · exact Or.inr j
    have w : on3 (X.pt a) (X.pt b) (X.pt k) v r := ⟨av,bv,hk⟩
    have nc : c ≠ k := by
      intro e
      subst k
      exact ne (Plane827.unique (X.general _ _ _ g.1 g.2.1 g.2.2) p w).1
    have z := (X.two a b r).mpr ⟨c,k,nc,X.liftCircle g p,X.liftCircle ⟨g.1,Ne.symm i,Ne.symm j⟩ w⟩
    omega
  · rintro w ⟨aw,bw,k⟩
    rcases threeCenters (X.sep _ _ g.1) p.1 p.2.1 av bv aw bw with e|e|e
    · contradiction
    · subst w; exact False.elim ((k c p.2.2).elim g.2.1.symm g.2.2.symm)
    · exact e.symm

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem diameterCap (a b u : Pt K) (r : K) (p : d a u=r) (q : d b u=r) :
    d a b ≤ 4*r := by
  let v : Pt K := (a.1+b.1-u.1,a.2+b.2-u.2)
  have t : 0 ≤ d u v := by
    by_cases e : u=v
    · rw [e]; unfold d; grind
    · have := distPositive u v e; grind
  have eq : d a b + d u v = 4*r := by
    unfold d at *
    simp only [v]; grind
  grind

theorem patternCap (r : K) (p : X.trianglePattern r) (i j : V) (ne : i ≠ j) :
    d (X.pt i) (X.pt j) ≤ 4*r := by
  obtain ⟨a,b,c,_,t⟩ := p
  have h := t i j ne
  split at h
  · obtain ⟨_,u,_,m⟩ := X.oneWitness h
    exact diameterCap _ _ _ _ m.1 m.2.1
  · obtain ⟨_,_,u,_,_,_,_,m,_⟩ := X.centers h
    exact diameterCap _ _ _ _ m.1 m.2.1

def threeOrdinary (r : K) :=
  ∃ a b c, [a,b,c].Nodup ∧ ∀ i j : V, i ≠ j →
    d (X.pt i) (X.pt j) < 4*r ∧
    (if i ∈ [a,b,c] ∧ j ∈ [a,b,c] then
      ∃ v, X.ordinaryAt r i j v ∧ ∀ w, X.ordinaryAt r i j w → w=v
    else ∀ v, ¬X.ordinaryAt r i j v)

theorem higherPattern {s r : K} (low : X.trianglePattern s) (high : X.trianglePattern r)
    (lt : s < r) : X.threeOrdinary r := by
  obtain ⟨a,b,c,n,t⟩ := high
  refine ⟨a,b,c,n,?_⟩
  intro i j ij
  have bound : d (X.pt i) (X.pt j) < 4*r := by
    have := X.patternCap s low i j ij
    grind
  refine ⟨bound,?_⟩
  have h := t i j ij
  split
  next v =>
    rw [if_pos v] at h
    exact X.oneOrdinary h (by grind)
  next v =>
    rw [if_neg v] at h
    rintro u ⟨l,m,k⟩
    obtain ⟨b,ib,jb,hit⟩ := X.third h u l m
    exact (k b hit).elim ib.symm jb.symm

omit [Field K] [IsCharP K 0] [OrderedRing K] in
theorem leastSite (xs : List K) (h : xs ≠ []) : ∃ a ∈ xs, ∀ b ∈ xs, a ≤ b := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases v : xs=[]
    · subst xs; exact ⟨x,by simp,by simp⟩
    obtain ⟨a,ma,lo⟩ := ih v
    by_cases e : x ≤ a
    · refine ⟨x,by simp,?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl|m
      · grind
      · have := lo b m; grind
    · refine ⟨a,by simp [ma],?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl|m
      · grind
      · exact lo b m

theorem threeFamilies (root : ∀ t : K, 0 < t → ∃ s, s*s=t) (unit : Unit37 K)
    (bad : X.Counter) (sm : X.collisionCount ≤ 5166) :
    ∃ rs : List K, rs.Nodup ∧ 3 ≤ rs.length ∧ ∀ r ∈ rs, X.threeOrdinary r := by
  obtain ⟨rs,n,sz,ok⟩ := X.fourPatterns (unitToOrdinary root unit) bad sm
  obtain ⟨a,ma,lo⟩ := leastSite rs (by intro h; rw [h] at sz; simp at sz)
  refine ⟨rs.erase a,n.erase _,?_,?_⟩
  · rw [List.length_erase_of_mem ma]; omega
  · intro r hr
    have m := List.mem_of_mem_erase hr
    have ne : r ≠ a := by rintro rfl; exact n.not_mem_erase hr
    have := lo r m
    exact X.higherPattern (ok a ma) (ok r m) (by grind)
#print axioms pattern
#print axioms fourPatterns
#print axioms threeFamilies
end Config
end
end Sites827
namespace Sites827
open HullLoss827 LinkSlots Plane827
noncomputable section
open Classical
set_option maxHeartbeats 300000
namespace Config
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 0] (X : Config K)
def major (r : K) : Int := if 468 ≤ X.Q r then 1 else 0

def denseRs := X.palette.filter (testP (fun r => 468 ≤ X.Q r))
def minor (r : K) : Int := if X.Q r < 468 then X.Q r else 0
def lightMarks := X.palette.flatMap (fun r =>
  if X.Q r < 468 then all.flatMap (fun a => X.requests a r) else [])

theorem denseSize : (X.denseRs.length:Int) = tot X.palette X.major := by
  change num X.palette (fun r => 468 ≤ X.Q r) = _
  rw [numTot]
  apply Fan.equalSum
  intro r _
  unfold major
  split <;> simp_all

omit [IsCharP K 0] in
theorem requestUpper (a : V) (r : K) : ((X.requests a r).length:Int) ≤ 2*X.q a r := by
  rw [requests,blockLength,← X.fromTotal]
  apply mono
  intro b _
  rw [List.length_map]
  change num (ns a) (X.bothEnds a r b) ≤ _
  rw [numTot]
  apply mono
  intro c _
  unfold bothEnds fromTwo E
  grind

theorem lightUpper : (X.lightMarks.length:Int) ≤ 2*tot X.palette X.minor := by
  rw [lightMarks,blockLength,← scale]
  apply mono
  intro r _
  unfold minor
  split
  · rw [blockLength,Q,← scale]
    exact mono _ _ _ (fun a _ => X.requestUpper a r)
  · simp

theorem lightCost :
    3116880*tot X.palette X.major + (-2340)*(2*X.collisionCount) +
    6660*tot X.palette X.minor ≤ 864*tot X.palette X.extra := by
  rw [← X.qTotal,← linearSum]
  rw [← Int.one_mul (tot X.palette (fun r => 3116880*X.major r + (-2340)*X.Q r))]
  rw [← linearSum,← scale]
  apply mono
  intro r _
  obtain ⟨l,u,g⟩ := X.curveExtra r
  unfold minor major
  by_cases h : 468 ≤ X.Q r
  · have := Int.mul_nonneg (show 0 ≤ X.Q r-468 by omega) (show 0 ≤ 1332-X.Q r by omega)
    rw [if_pos h,if_neg (by omega)]
    grind
  · have := Int.mul_nonneg l (show 0 ≤ 468-X.Q r by omega)
    rw [if_neg h,if_pos (by omega)]
    grind

theorem highCost :
    6646680*tot X.palette X.large + (-4990)*(2*X.collisionCount) +
    6660*tot X.palette X.minor ≤ 864*tot X.palette X.extra := by
  rw [← X.qTotal,← linearSum]
  rw [← Int.one_mul (tot X.palette (fun r => 6646680*X.large r + (-4990)*X.Q r))]
  rw [← linearSum,← scale]
  apply mono
  intro r _
  obtain ⟨l,u,g⟩ := X.curveExtra r
  unfold minor large
  by_cases h : 998 ≤ X.Q r
  · have := Int.mul_nonneg (show 0 ≤ X.Q r-998 by omega) (show 0 ≤ 1332-X.Q r by omega)
    rw [if_pos h,if_neg (by omega)]
    grind
  · have := Int.mul_nonneg l (show 0 ≤ 998-X.Q r by omega)
    rw [if_neg h]
    have := Int.mul_nonneg l (show 0 ≤ 1332-X.Q r by omega)
    split <;> grind

omit [IsCharP K 0] in
theorem permCoord {xs ys : List V} (h : xs.Perm ys) (g : V → K) :
    (xs.map g).sum = (ys.map g).sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [List.sum_cons,ih]
  | swap => simp [List.sum_cons]; grind
  | trans _ _ i j => exact i.trans j

def frame (ys : List V) (b e f c : V) :=
  ys.Perm [b,e,f,c] ∧ [b,e,f,c].Nodup ∧ balanced (X.pt b) (X.pt f) (X.pt e) (X.pt c)
def border (ys : List V) (es : List Edge) :=
  es.length = 4 ∧ ∀ b e f c, X.frame ys b e f c → norm b e ∈ es
def rim (ys : List V) :=
  if h : ∃ es, X.border ys es then h.choose else []

omit [IsCharP K 0] in
theorem rimSize (ys : List V) : (X.rim ys).length ≤ 4 := by
  unfold rim
  split
  next h => exact Nat.le_of_eq h.choose_spec.1
  next => simp

theorem onRim {ys : List V} {b e f c : V} (h : X.frame ys b e f c) :
    norm b e ∈ X.rim ys := by
  have ex : ∃ es, X.border ys es := by
    refine ⟨[norm b e,norm e f,norm f c,norm c b],rfl,?_⟩
    intro i j k l w
    have p := w.1.symm.trans h.1
    have s := permCoord p (fun x => (X.pt x).1)
    have t := permCoord p (fun x => (X.pt x).2)
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at s t
    have m := h.2.2
    have n := w.2.2
    unfold balanced at m n
    have u := p.mem_iff.mp (show i ∈ [i,j,k,l] by simp)
    have v := p.mem_iff.mp (show j ∈ [i,j,k,l] by simp)
    have nd := w.2.1
    simp [List.nodup_cons] at nd
    have d : ¬ balanced (X.pt b) (X.pt f) (X.pt i) (X.pt j) := by
      intro eq
      unfold balanced at eq
      have jk : j = k := X.inj (Prod.ext (by grind) (by grind))
      grind
    have sw := normSwap i j
    unfold balanced at d
    simp only [List.mem_cons,List.not_mem_nil,or_false] at u v ⊢
    grind
  rw [rim,dif_pos ex]
  exact ex.choose_spec.2 _ _ _ _ h

def candidates (p : Path) (r : K) :=
  (X.rim (read all p)).flatMap (fun z =>
    (X.complete z.1 z.2 r).map (fun a => (a,z.2,X.mate a r z.2 z.1)))
def bill := X.multis.flatMap (fun p => X.denseRs.flatMap (X.candidates p))

theorem billBound : (X.bill.length:Int) ≤ 8*tot X.palette X.major*X.cube.multi := by
  have w := (pathSizes X.cube 4).2.1
  change (X.multis.length:Int)=X.cube.multi at w
  rw [bill,blockLength,← w,← X.denseSize]
  apply boundedSum
  intro p
  rw [blockLength]
  apply boundedSum
  intro r
  rw [candidates,blockLength]
  apply Int.le_trans (boundedSum _ _ 2 (by
    intro z; rw [List.length_map,X.cardinal]; have := X.cap z.1 z.2 r; omega))
  have := X.rimSize (read all p)
  omega
theorem heavyMem {a b c e f : V} {r : K} (hr : r ∈ X.denseRs) (lt : e<b)
    (n : [a,b,e,c,f].Nodup) (u : X.tri a b c r) (v : X.tri a b e r)
    (w : X.tri a c f r) (g : X.tri a e f r) :
    (a,b,c) ∈ X.bill := by
  let l := [b,e,f,c]
  let test := fun i => decide (i ∈ l)
  let p := all.map test
  have nd : [a,b,e,f,c].Nodup := by simp [List.nodup_cons] at n ⊢; grind
  have sq : X.Cycle p := ⟨a,b,e,f,c,r,nd,v,g,swapEdge w,swapEdge u,rfl⟩
  obtain ⟨t,mt,s,ms,ne,ht,hs⟩ := X.squareTickets p sq
  have mp : p ∈ X.multis := ht ▸ twoRecords X.tickets _ _ mt ms ne (ht.trans hs.symm) 4
  have eq : read all p = all.filter test := by
    have z := encoded test 0 all
    unfold p; rw [← z.1,z.2.2]
  have set (i : V) : i ∈ read all p ↔ i ∈ [b,e,f,c] := by
    rw [eq,List.mem_filter]; simp [all,test,l]

  have bal : balanced (X.pt b) (X.pt f) (X.pt e) (X.pt c) := by
    simp [List.nodup_cons] at nd
    exact (Plane827.square X.four
      (X.sep a b (by grind)) (X.sep a e (by grind)) (X.sep a f (by grind))
      (X.sep a c (by grind)) (fun he => (show b ≠ f by grind) (X.inj he))
      (fun he => (show e ≠ c by grind) (X.inj he))
      (X.general b f e (by grind) (by grind) (by grind))
      (X.general e c b (by grind) (by grind) (by grind))
      v g (swapEdge w) (swapEdge u)).1
  have fr : X.frame (read all p) b e f c :=
    ⟨(List.perm_ext_iff_of_nodup ((sub all p).nodup (List.nodup_finRange _))
      (List.nodup_cons.mp nd).2).mpr set,(List.nodup_cons.mp nd).2,bal⟩
  have inc := X.onRim fr
  rw [norm,if_neg (Fin.not_lt.mpr (Fin.le_of_lt lt))] at inc
  have ce : c ≠ e := by simp [List.nodup_cons] at nd; grind
  refine List.mem_flatMap.mpr ⟨p,mp,List.mem_flatMap.mpr ⟨r,hr,
    List.mem_flatMap.mpr ⟨(e,b),inc,List.mem_map.mpr ⟨a,
      (X.belongs e b a r).mpr (X.rotate (swapEdge v)),?_⟩⟩⟩⟩
  simp [X.mateSpec ce u v]
theorem chooseHeavy {a b c e f : V} {r : K} (hr : r ∈ X.denseRs) (ce : c ≠ e) (bf : b ≠ f) (ef : e ≠ f)
    (u : X.tri a b c r) (v : X.tri a b e r) (w : X.tri a c f r) :
    (a,b,c) ∈ X.bill ++ X.used := by
  have i := ((X.spec _ _ _ _).mp u).1
  have j := ((X.spec _ _ _ _).mp v).1
  have k := ((X.spec _ _ _ _).mp w).1
  have n : [a,b,e,c,f].Nodup := by
    simp [List.nodup_cons]; unfold good at *; grind
  have sep := disjointNorm n
  have ne : norm b e ≠ norm c f := fun h => sep.1 (congrArg Prod.fst h)
  let t := (norm b e,norm c f)
  have no : pathTag a t.1 t.2 ∉ X.cleanPaths := by
    intro hp
    apply X.cleanBits _ hp
    have m (x : V) : x ∈ read all (pathTag a t.1 t.2) ↔ x ∈ [a,b,e,c,f] := by
      let g := fun y => decide (y ∈ [a,t.1.1,t.1.2,t.2.1,t.2.2])
      have z := encoded g 0 all
      change x ∈ read all (all.map g) ↔ _
      rw [← z.1,z.2.2,List.mem_filter]
      simp only [g,t,norm]
      split <;> split <;> simp [all] <;> grind
    exact ⟨a,b,c,e,r,⟨(m a).mpr (by simp),(m b).mpr (by simp),(m c).mpr (by simp)⟩,
      (m e).mpr (by simp),ce,u,v⟩
  have ht : t ∈ X.rejected a r := by
    have h : t ∈ X.disj a r := List.mem_filter.mpr
      ⟨inPairs (X.edgeMem v) (X.edgeMem w) ne,by simp [t,sep]⟩
    exact List.mem_filter.mpr ⟨h,by simp [keep,orderTag,no]⟩
  have mr := (X.paletteSpec a b c).2
  rw [((X.spec _ _ _ _).mp u).2] at mr
  rw [List.mem_append]
  by_cases hh : e<b ∧ X.tri a e f r
  · exact Or.inl (X.heavyMem hr hh.1 n u v w hh.2)
  right
  refine List.mem_flatMap.mpr ⟨a,List.mem_finRange _,List.mem_flatMap.mpr
    ⟨r,mr,List.mem_map.mpr ⟨t,ht,?_⟩⟩⟩
  have eq := X.mateSpec ce u v
  have nc : ¬ X.tri a e c r := by
    intro h
    have := X.atMostTwo _ _ _ _ _ _ (swapEdge h) (swapEdge u) w
    grind
  have be := j.2.2
  simp only [select,t,norm]
  split <;> split <;> simp only <;> split <;> grind
open TripleCharge (three threeRecords surplus)

def shortTriples (p : Path) :=
  let xs := (read all p).take 4
  xs.flatMap (fun a => (xs.erase a).flatMap (fun b => xs.map (fun c => (a,b,c))))
def shortMarks := X.crowded.flatMap shortTriples

theorem shortMem {a b c e : V} {r : K} (ne : c ≠ e)
    (u : X.tri a b c r) (v : X.tri a b e r) (w : X.tri a c e r) :
    (a,b,c) ∈ X.shortMarks := by
  have bc := ((X.spec _ _ _ _).mp u).1.2.2
  have be := ((X.spec _ _ _ _).mp v).1.2.2
  obtain ⟨t,mt,bt,_,ht⟩ := X.ticket ne u v
  obtain ⟨s,ms,cs,_,hs⟩ := X.ticket be (swapEdge u) w
  have eq : trace t=trace s := by
    rw [traceEq t _ ht,traceEq s _ hs]
    apply List.map_congr_left
    intro x _
    apply Bool.eq_iff_iff.mpr
    simp; grind
  obtain ⟨d,md,ed,_,hd⟩ := X.ticket bc (swapEdge v) (swapEdge w)
  have eqd : trace t=trace d := by
    rw [traceEq t _ ht,traceEq d _ hd]
    apply List.map_congr_left
    intro x _
    apply Bool.eq_iff_iff.mpr
    simp; grind
  have m : trace t ∈ X.crowded := threeRecords X.tickets _ _ _ mt ms md
    (by grind) (by grind) (by grind) eq eqd 4
  have len := (traceSize t all List.length_finRange).2
  rw [X.rankTickets _ mt] at len
  refine List.mem_flatMap.mpr ⟨_,m,?_⟩
  simp only [shortTriples,List.take_of_length_le (show (read all (trace t)).length ≤ 4 by omega)]
  exact List.mem_flatMap.mpr ⟨a,(ht a).mpr (by simp),List.mem_flatMap.mpr
    ⟨b,(List.mem_erase_of_ne (Ne.symm ((X.spec _ _ _ _).mp u).1.1)).mpr ((ht b).mpr (by simp)),List.mem_map.mpr ⟨c,(ht c).mpr (by simp),rfl⟩⟩⟩

theorem shortBound : (X.shortMarks.length:Int) ≤ 48*(X.crowded.length:Int) := by
  rw [shortMarks,blockLength]
  apply boundedSum
  intro p
  let xs := (read all p).take 4
  have l : xs.length ≤ 4 := by unfold xs; rw [List.length_take]; omega
  change ((xs.flatMap (fun a => (xs.erase a).flatMap (fun b => xs.map (fun c => (a,b,c))))).length:Int) ≤ 48
  rw [blockLength]
  apply Int.le_trans (b := tot xs (fun _ => 12))
  · apply mono
    intro a ha
    rw [blockLength]
    apply Int.le_trans (boundedSum _ _ 4 (by intro b; rw [List.length_map]; omega))
    rw [List.length_erase_of_mem ha]
    omega
  · apply Int.le_trans (boundedSum _ _ 12 (by intros; omega))
    omega

theorem tightCount : (X.marks.length:Int) ≤ 48*(X.crowded.length:Int)+2*tot X.palette X.minor+8*tot X.palette X.major*X.cube.multi+(X.used.length:Int) := by
  have sub : X.marks ⊆ X.lightMarks ++ (X.shortMarks ++ (X.bill ++ X.used)) := by
    intro z hz
    obtain ⟨a,_,m⟩ := List.mem_flatMap.mp hz
    obtain ⟨r,mr,t⟩ := List.mem_flatMap.mp m
    rw [List.mem_append]
    by_cases hlt : X.Q r < 468
    · left
      refine List.mem_flatMap.mpr ⟨r,mr,?_⟩
      rw [if_pos hlt]
      exact List.mem_flatMap.mpr ⟨a,List.mem_finRange _,t⟩
    right
    have hr : r ∈ X.denseRs := by
      simp only [denseRs,List.mem_filter,testP,decide_eq_true_eq]
      exact ⟨mr,Int.le_of_not_gt hlt⟩
    rcases z with ⟨x,b,c⟩
    obtain ⟨eq,u,h,g⟩ := X.reqSpec t
    change x=a at eq
    subst x
    obtain ⟨e,ce,v⟩ := X.alternate u h
    obtain ⟨f,bf,w⟩ := X.alternate (swapEdge u) g
    rw [List.mem_append]
    by_cases q : e=f
    · subst f; exact Or.inl (X.shortMem ce u v w)
    · exact Or.inr (X.chooseHeavy hr ce bf q u v w)
  have t := X.marksUnique.length_le_of_subset sub
  rw [List.length_append,List.length_append,List.length_append] at t
  have := X.shortBound
  have := X.billBound
  have := X.lightUpper
  omega

theorem focusDualNum (S G M H T A B : Int) (L E P W D N U J : Nat)
    (cv : 435897=L+E) (sh : 5*L ≤ 149*W+6*7770)
    (bound : W+H.toNat+J ≤ N) (cnt : (N:Int)=S)
    (cover : 4*E+D ≤ 2*P) (energy : G=34*23310+32*(2*S)-2*(P:Int))
    (first : M ≤ 64*(J:Int)+(D:Int)) (second : M ≤ 48*(J:Int)+2*A+8*B*H+(U:Int))
    (du : D=2*U) (price : 24*S ≤ G+6*M) (eq : T=G+M-4*S) :
    4568760+5*T+596*H+276*(J:Int) ≤ 896*S ∧
    4568760+4*T ≤ 876*S+20*A+10*(8*B*H)-596*H-116*(J:Int) := by omega

theorem focusDual (bad : X.Counter) :
    4568760+5*tot X.palette X.extra+596*X.cube.multi+276*(X.crowded.length:Int) ≤ 896*X.collisionCount ∧
    4568760+4*tot X.palette X.extra ≤ 876*X.collisionCount+20*tot X.palette X.minor+10*(8*tot X.palette X.major*X.cube.multi)-596*X.cube.multi-116*(X.crowded.length:Int) := by
  have mm : X.families.length = X.cube.missed := by
    have h := (pathSizes X.cube.present.up 5).1
    unfold families cleanPaths Shadow37.Cube.missed
    rw [List.length_map,← h,Int.toNat_natCast]
  have cv := X.remaining bad
  rw [mm] at cv
  obtain ⟨eq,sh,_⟩ := Shadow37.Cube.count X.cube X.layer
  have mx : X.cube.mass.toNat=X.tickets.length := by
    rw [cube,Collision37.Ticket.mass,Int.toNat_natCast]
  have extra := surplus X.cube 4 X.layer
  have w := Shadow37.Cube.witnesses X.cube 4 X.layer
  have nn := (Shadow37.Cube.indicator _ 4 w.1).2
  have bound := TripleCharge.auxMass _ _ _ _ nn w.2.1 extra
  rw [mx] at bound
  exact focusDualNum _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq sh bound X.lengthTickets cv X.energyTotal
    X.firstCount X.tightCount X.usedLen X.price X.extraEq

theorem minorPrice :
    0 ≤ tot X.palette X.minor ∧ 4320*tot X.palette X.minor ≤ 864*tot X.palette X.extra := by
  have zero (xs : List K) : tot xs (fun _ => 0) = 0 := by
    induction xs <;> simp_all [tot]
  constructor
  · rw [← zero X.palette]
    apply mono
    intro r _
    have := (X.curveExtra r).1
    unfold minor; split <;> omega
  · rw [← scale,← scale]
    apply mono
    intro r _
    obtain ⟨l,u,g⟩ := X.curveExtra r
    unfold minor
    split
    · have := Int.mul_nonneg l (show 0 ≤ 468-X.Q r by omega)
      grind
    · have := Int.mul_nonneg l (show 0 ≤ 1332-X.Q r by omega)
      grind

theorem concentrateNum (S H T A B C : Int) (J : Nat)
    (h : 0 ≤ H)
    (cost : 4568760+5*T+596*H+276*(J:Int) ≤ 896*S ∧
      4568760+4*T ≤ 876*S+20*A+10*(8*B*H)-596*H-116*(J:Int))
    (p : 0 ≤ A ∧ 4320*A ≤ 864*T)
    (q : 3116880*B + (-2340)*(2*S) + 6660*A ≤ 864*T)
    (high : 6646680*C + (-4990)*(2*S) + 6660*A ≤ 864*T)
    (tight : 1670*(2*S)+(-2224440)*C ≤ 864*T ∧ 6646680*C+(-4990)*(2*S) ≤ 864*T) :
    5214 ≤ S := by
  apply Classical.byContradiction
  intro small
  have upper (k : Int) (le : B ≤ k) : 8*B*H ≤ 8*k*H := by
    have := Int.mul_nonneg (show 0 ≤ 8*k-8*B by omega) h
    rw [Int.sub_mul] at this
    omega
  by_cases a : B ≤ 7
  · have := upper 7 a; omega
  by_cases b : B ≤ 8
  · have := upper 8 b; by_cases hc : C ≤ 7 <;> omega
  by_cases c : B ≤ 9
  · have := upper 9 c; omega
  by_cases d : B ≤ 10
  · have := upper 10 d; omega
  by_cases e : B ≤ 11
  · have := upper 11 e; omega
  by_cases f : B ≤ 12
  · have := upper 12 f; omega
  have := upper 13 (by omega)
  omega

theorem necessaryConcentration (bad : X.Counter) : 5214 ≤ X.collisionCount := by
  have w := (pathSizes X.cube 4).2.1
  exact concentrateNum _ _ _ _ _ _ _ (by omega) (X.focusDual bad) X.minorPrice X.lightCost X.highCost X.totalTight

theorem rainbowConcentration (small : X.collisionCount ≤ 5213) :
    ∃ ys : List V, ys.Nodup ∧ ys.length=5 ∧ ¬X.witness ys := by
  apply Classical.byContradiction
  intro n
  have bad : X.Counter := by
    intro ys nd sz
    exact Classical.byContradiction (fun h => n ⟨ys,nd,sz,h⟩)
  have := X.necessaryConcentration bad
  omega

#print axioms necessaryConcentration
#print axioms rainbowConcentration
end Config
end
end Sites827
namespace Sites827
open HullLoss827 LinkSlots Plane827
noncomputable section
open Classical
set_option maxHeartbeats 2000000
namespace Config
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 0] (X : Config K)
open TripleCharge (surplus)

def volume (r : K) := tot all (fun a => ((X.requests a r).length:Int))
def tax (r : K) := if X.Q r < 468 then X.volume r else 0
def net (r : K) := 1*(1*X.G r + 2*X.volume r + (-4)*X.Q r) + (-2)*X.tax r

theorem volumeSum : tot X.palette X.volume = X.marks.length := by
  let f := fun a r => ((X.requests a r).length:Int)
  change tot X.palette (fun r => tot all (fun a => f a r)) = _
  rw [← exchange all X.palette f,marks,blockLength]
  apply Fan.equalSum
  intro a _
  exact (blockLength _ _).symm

theorem taxSum : tot X.palette X.tax = X.lightMarks.length := by
  rw [lightMarks,blockLength]
  apply Fan.equalSum
  intro r _
  unfold tax
  split
  · exact (blockLength _ _).symm
  · rfl

theorem netSum : tot X.palette X.net =
    tot X.palette X.G + 2*(X.marks.length:Int) - 8*X.collisionCount - 2*(X.lightMarks.length:Int) := by
  unfold net
  rw [linearSum _ _ X.tax,X.taxSum]
  have z : tot X.palette (fun r => 1*X.G r + 2*X.volume r + (-4)*X.Q r) =
      tot X.palette (fun r => 1*(1*X.G r + 2*X.volume r) + (-4)*X.Q r) := by simp
  rw [z,linearSum _ _ X.Q,linearSum _ X.G X.volume,X.volumeSum,X.qTotal]
  omega

theorem netRow (r : K) :
    X.extra r = X.G r + X.volume r - 2*X.Q r ∧
    X.volume r ≤ 2*X.Q r ∧ 12*X.Q r ≤ X.G r + 6*X.volume r := by
  let f := fun a => ((X.requests a r).length:Int)
  let g := fun a => X.loss a r
  let q := fun a => X.q a r
  have t := mono all (fun a => 12*q a) (fun a => 1*g a+6*f a) (by
    intro a _
    rw [Int.one_mul]
    exact priceNum _ _ _ _ (X.limits a r).2.1 (X.limits a r).2.2.1
      (X.limits a r).2.2.2 (X.localLoss a r) (by unfold f; omega) (X.requestBound a r))
  rw [scale,linearSum _ g f] at t
  have u := mono all f (fun a => 2*q a) (fun a _ => X.requestUpper a r)
  rw [scale] at u
  change X.extra r = tot all g + tot all f - 2*tot all q ∧
    tot all f ≤ 2*tot all q ∧ 12*tot all q ≤ tot all g + 6*tot all f
  refine ⟨?_,u,by omega⟩
  have z : X.extra r = 1*(1*tot all g + 1*tot all f)+(-2)*tot all q := by
    rw [← linearSum,← linearSum]
    apply Fan.equalSum
    intro a _
    unfold excess f g q
    omega
  omega
theorem netCount : (X.marks.length:Int) ≤ 48*(X.crowded.length:Int)+(X.lightMarks.length:Int)+8*tot X.palette X.major*X.cube.multi+(X.used.length:Int) := by
  have sub : X.marks ⊆ X.lightMarks ++ (X.shortMarks ++ (X.bill ++ X.used)) := by
    intro z hz
    obtain ⟨a,_,m⟩ := List.mem_flatMap.mp hz
    obtain ⟨r,mr,t⟩ := List.mem_flatMap.mp m
    rw [List.mem_append]
    by_cases hlt : X.Q r < 468
    · left
      refine List.mem_flatMap.mpr ⟨r,mr,?_⟩
      rw [if_pos hlt]
      exact List.mem_flatMap.mpr ⟨a,List.mem_finRange _,t⟩
    right
    have hr : r ∈ X.denseRs := by
      simp only [denseRs,List.mem_filter,testP,decide_eq_true_eq]
      exact ⟨mr,Int.le_of_not_gt hlt⟩
    rcases z with ⟨x,b,c⟩
    obtain ⟨eq,u,h,g⟩ := X.reqSpec t
    change x=a at eq
    subst x
    obtain ⟨e,ce,v⟩ := X.alternate u h
    obtain ⟨f,bf,w⟩ := X.alternate (swapEdge u) g
    rw [List.mem_append]
    by_cases q : e=f
    · subst f; exact Or.inl (X.shortMem ce u v w)
    · exact Or.inr (X.chooseHeavy hr ce bf q u v w)
  have t := X.marksUnique.length_le_of_subset sub
  rw [List.length_append,List.length_append,List.length_append] at t
  have := X.shortBound
  have := X.billBound
  omega

theorem netDualNum (S G M H T A B Z : Int) (L E P W D N U J : Nat)
    (cv : 435897=L+E) (sh : 5*L ≤ 149*W+6*7770)
    (bound : W+H.toNat+J ≤ N) (cnt : (N:Int)=S)
    (cover : 4*E+D ≤ 2*P) (energy : G=34*23310+32*(2*S)-2*(P:Int))
    (first : M ≤ 64*(J:Int)+(D:Int)) (second : M ≤ 48*(J:Int)+A+8*B*H+(U:Int))
    (du : D=2*U) (eq : T=G+M-4*S) (zn : Z=G+2*M-8*S-2*A) :
    4568760+5*T+596*H+276*(J:Int) ≤ 896*S ∧
    4568760+5*Z ≤ 876*S+10*(8*B*H)-596*H-116*(J:Int) := by omega

theorem netDual (bad : X.Counter) :
    4568760+5*tot X.palette X.extra+596*X.cube.multi+276*(X.crowded.length:Int) ≤ 896*X.collisionCount ∧
    4568760+5*tot X.palette X.net ≤ 876*X.collisionCount+10*(8*tot X.palette X.major*X.cube.multi)-596*X.cube.multi-116*(X.crowded.length:Int) := by
  have mm : X.families.length = X.cube.missed := by
    have h := (pathSizes X.cube.present.up 5).1
    unfold families cleanPaths Shadow37.Cube.missed
    rw [List.length_map,← h,Int.toNat_natCast]
  have cv := X.remaining bad
  rw [mm] at cv
  obtain ⟨eq,sh,_⟩ := Shadow37.Cube.count X.cube X.layer
  have mx : X.cube.mass.toNat=X.tickets.length := by
    rw [cube,Collision37.Ticket.mass,Int.toNat_natCast]
  have extra := surplus X.cube 4 X.layer
  have w := Shadow37.Cube.witnesses X.cube 4 X.layer
  have nn := (Shadow37.Cube.indicator _ 4 w.1).2
  have bound := TripleCharge.auxMass _ _ _ _ nn w.2.1 extra
  rw [mx] at bound
  exact netDualNum _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq sh bound X.lengthTickets cv X.energyTotal
    X.firstCount X.netCount X.usedLen X.extraEq X.netSum

theorem netPiece (q g m t : Int) (h : 0 ≤ q ∧ q ≤ 1332 ∧ q*(1332-q) ≤ 144*g)
    (v : 5*(q*(1332-q)) ≤ 864*t)
    (mn : 0 ≤ m) (w : t = g+m-2*q ∧ m ≤ 2*q ∧ 12*q ≤ g+6*m) :
    let b : Int := if 468 ≤ q then 1 else 0
    let c : Int := if 900 ≤ q then 1 else 0
    let a := if q < 468 then q else 0
    let z := 1*(1*g+2*m+(-4)*q)+(-2)*(if q < 468 then m else 0)
    z ≤ t ∧ 4*t ≤ 5*z+14*a ∧
    2*q+(-2664)*c ≤ 1*z ∧
    2106000*b+(-1866240)*c+(-180)*q ≤ 1080*z ∧
    4127760*b+1866240*c+(-4500)*q+6660*a ≤ 1080*z := by
  dsimp only
  obtain ⟨l,u,gq⟩ := h
  have pos := Int.mul_nonneg l (show 0 ≤ 1332-q by omega)
  by_cases i : q < 468
  · have := Int.mul_nonneg l (show 0 ≤ 468-q by omega)
    rw [if_pos i,if_neg (show ¬468 ≤ q by omega),if_neg (show ¬900 ≤ q by omega),if_pos i]
    grind
  rw [if_neg i,if_pos (show 468 ≤ q by omega),if_neg i]
  by_cases j : 900 ≤ q
  · rw [if_pos j]
    have := Int.mul_nonneg (show 0 ≤ q-900 by omega) (show 0 ≤ 1332-q by omega)
    grind
  · rw [if_neg j]
    have := Int.mul_nonneg (show 0 ≤ q-468 by omega) (show 0 ≤ 900-q by omega)
    have := Int.mul_nonneg l (show 0 ≤ 900-q by omega)
    grind

theorem netTotals :
    let z := tot X.palette X.net
    let b := tot X.palette X.major
    let c := tot X.palette X.big
    let a := tot X.palette X.minor
    let s := X.collisionCount
    z ≤ X.T ∧ 4*X.T ≤ 5*z+14*a ∧ 2*(2*s)+(-2664)*c ≤ 1*z ∧
    2106000*b+(-1866240)*c+(-180)*(2*s) ≤ 1080*z ∧
    4127760*b+1866240*c+(-4500)*(2*s)+6660*a ≤ 1080*z := by
  have row (r : K) := netPiece _ _ _ _ (X.radiusBound r) (X.curveExtra r).2.2 (Graph37.nonneg (fun a => ((X.requests a r).length:Int)) (fun a => Int.natCast_nonneg _)) (X.netRow r)
  dsimp only
  unfold T
  rw [← X.qTotal]
  refine ⟨mono _ _ _ (fun r _ => (row r).1),?_,?_,?_,?_⟩
  · rw [← scale,← linearSum]
    exact mono _ _ _ (fun r _ => (row r).2.1)
  · rw [← linearSum,← scale]
    exact mono _ _ _ (fun r _ => (row r).2.2.1)
  · rw [← linearSum,← Int.one_mul (tot X.palette (fun r => 2106000*X.major r + (-1866240)*X.big r)),
      ← linearSum,← scale]
    apply mono
    intro r _
    rw [Int.one_mul]
    exact (row r).2.2.2.1
  · rw [← linearSum,← Int.one_mul (tot X.palette (fun r => 4127760*X.major r + 1866240*X.big r)),
      ← linearSum,← Int.one_mul (tot X.palette (fun r => 1*(4127760*X.major r + 1866240*X.big r) + (-4500)*X.Q r)),
      ← linearSum,← scale]
    apply mono
    intro r _
    simp only [Int.one_mul]
    exact (row r).2.2.2.2

theorem netRange (S H T A B C Z : Int) (J : Nat)
    (h : 0 ≤ H) (p : 0 ≤ A)
    (cost : 4568760+5*T+596*H+276*(J:Int) ≤ 896*S ∧
      4568760+5*Z ≤ 876*S+10*(8*B*H)-596*H-116*(J:Int))
    (bounds : Z ≤ T ∧ 4*T ≤ 5*Z+14*A ∧ 2*(2*S)+(-2664)*C ≤ 1*Z ∧
      2106000*B+(-1866240)*C+(-180)*(2*S) ≤ 1080*Z ∧
      4127760*B+1866240*C+(-4500)*(2*S)+6660*A ≤ 1080*Z)
    (light : 3116880*B + (-2340)*(2*S) + 6660*A ≤ 864*T) (sm : S ≤ 5216) (bc : C ≤ B) (lo : 5214 ≤ S) :
    B=8 ∧ C=8 ∧ T ≤ 2360 ∧ Z ≤ 1543 := by
  have upper (k : Int) (le : B ≤ k) : 8*B*H ≤ 8*k*H := by
    have := Int.mul_nonneg (show 0 ≤ 8*k-8*B by omega) h
    rw [Int.sub_mul] at this
    omega
  by_cases a : B ≤ 7
  · have := upper 7 a; omega
  by_cases b : B ≤ 8
  · have := upper 8 b
    have eq : C=8 := by omega
    subst C
    omega
  by_cases c : B ≤ 9
  · have := upper 9 c; by_cases h : C ≤ 7 <;> omega
  by_cases d : B ≤ 10
  · have := upper 10 d; by_cases h : C ≤ 7 <;> omega
  by_cases e : B ≤ 11
  · have := upper 11 e; by_cases h : C ≤ 7 <;> omega
  by_cases f : B ≤ 12
  · have := upper 12 f; by_cases h : C ≤ 7 <;> omega
  have := upper 13 (by omega)
  omega
end Config
open Lean.Grind
namespace NetDeficit
open Graph37
variable (G : Graph)
def high (i : V) : Int := if 17 ≤ G.d i then 1 else 0
def H := sum (high G)
def a (i : V) := high G i * G.d i
def b (i : V) := (1-high G i)*G.d i
def flow (i j : V) := (1-high G i)*G.edge i j*high G j
def outflow (i : V) := sum (flow G i)
def incoming (i : V) := sum (fun j => flow G j i)
theorem bit (i : V) : high G i=0 ∨ high G i=1 := by unfold high; split <;> simp

theorem sumLe (f g : V → Int) (h : ∀ i, f i ≤ g i) : sum f ≤ sum g :=
  mono all _ _ (fun i _ => h i)

theorem flowBounds (i : V) : 0 ≤ outflow G i ∧ outflow G i ≤ b G i ∧ outflow G i ≤ H G := by
  have e : b G i = sum (fun j => (1-high G i)*G.edge i j) :=
    (scale all (G.edge i) (1-high G i)).symm
  rw [e]
  have z (j : V) := G.binary i j
  unfold outflow H flow
  refine ⟨nonneg _ ?_,sumLe _ _ ?_,sumLe _ _ ?_⟩ <;> intro j <;>
    rcases bit G i with h|h <;> rcases bit G j with k|k <;> have := z j <;> grind

theorem flowIn (i : V) : a G i ≤ (H G-1)*high G i + incoming G i := by
  by_cases e : high G i = 0
  · have eq : (fun j => flow G j i) = fun _ => (0:Int) := by
      funext j; simp [flow,e]
    unfold incoming a
    rw [eq,e]
    have := nonneg (fun _ => (0:Int)) (fun _ => Int.le_refl _)
    rw [Int.zero_mul,Int.mul_zero,Int.zero_add]; exact this
  have one := (bit G i).resolve_left e
  have u := sumLe (G.edge i)
    (fun j => (if i=j then high G j-1 else high G j)+flow G j i) (by
      intro j
      by_cases h : i=j
      · subst j; simp [one,flow,G.loopless]
      have := G.binary i j
      rw [if_neg h,flow,G.symm j i,one]
      rcases bit G j with k|k <;> grind)
  rw [Graph37.plus,diag] at u
  rw [a,one,Int.one_mul,Int.mul_one]
  exact u

theorem scalar (d h c e : Int) (lo : 0 ≤ d) (hi : d ≤ 36)
    (p : 17 ≤ d → 4*(36-d) ≤ e) (q : d < 17 → (32-d)*d ≤ 2*e)
    (hc : 0 ≤ c) (ch : c ≤ h) (cd : c ≤ ((1:Int)-(if 17 ≤ d then (1:Int) else 0))*d) :
    let i : Int := if 17 ≤ d then 1 else 0
    17*i ≤ i*d ∧ i*d ≤ 36*i ∧ 0 ≤ (1-i)*d ∧
    288*i + (-8)*(i*d)+15*((1-i)*d) ≤ 2*e ∧
    288*i + (-8)*(i*d)+(15-h)*((1-i)*d)+17*c ≤ 2*e := by
  dsimp only
  split
  next => grind
  next =>
    have ll : c ≤ d := by split at cd <;> omega
    have u := Int.mul_nonneg (show 0 ≤ 17-d by omega) (show 0 ≤ d-c by omega)
    have v := Int.mul_nonneg (show 0 ≤ h-c by omega) lo
    have := Int.mul_nonneg (show 0 ≤ 17-d by omega) lo
    grind

theorem finish (h x y c t : Int) (hn : 0 ≤ h) (xs : 17*h ≤ x) (xu : x ≤ 36*h)
    (yn : 0 ≤ y) (l : 0 ≤ x+y) (u : x+y ≤ 230)
    (cy : c ≤ y) (xc : x ≤ (h-1)*h+c)
    (s : 288*h+(-8)*x+15*y ≤ 2*t)
    (w : 288*h+(-8)*x+(15-h)*y+17*c ≤ 2*t) :
    69*(x+y) ≤ 10*t := by
  have splitH : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 ∨ h=7 ∨ h=8 ∨ h=9 ∨
      h=10 ∨ h=11 ∨ h=12 ∨ h=13 := by omega
  rcases splitH with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst_vars <;> omega
theorem estimate (e : V → Int) (lo : ∀ i, 0 ≤ G.d i) (hi : ∀ i, G.d i ≤ 36)
    (p : ∀ i, 17 ≤ G.d i → 4*(36-G.d i) ≤ e i)
    (q : ∀ i, G.d i < 17 → (32-G.d i)*G.d i ≤ 2*e i)
    (l : 0 ≤ sum G.d) (u : sum G.d ≤ 230) :
    69*sum G.d ≤ 10*sum e := by
  have eq : sum G.d = sum (a G)+sum (b G) := by
    rw [← Graph37.plus]
    apply congrArg sum
    funext i; unfold a b; grind
  have z (i : V) := scalar _ _ _ _ (lo i) (hi i) (p i) (q i)
    (flowBounds G i).1 (flowBounds G i).2.2 (flowBounds G i).2.1
  rw [eq] at l u ⊢
  apply finish (H G) _ _ (sum (outflow G))
  · exact nonneg _ (fun i => by rcases bit G i with h|h <;> omega)
  · rw [H,← Deficit.times]; exact sumLe _ _ (fun i => (z i).1)
  · rw [H,← Deficit.times]; exact sumLe _ _ (fun i => (z i).2.1)
  · exact nonneg _ (fun i => (z i).2.2.1)
  · exact l
  · exact u
  · exact sumLe _ _ (fun i => (flowBounds G i).2.1)
  · have t := sumLe _ _ (flowIn G)
    rw [Graph37.plus,Deficit.times] at t
    have same : sum (incoming G) = sum (outflow G) := (Graph37.swap (flow G)).symm
    rw [same] at t
    exact t
  · unfold H
    rw [← Deficit.times,← Deficit.times,← Deficit.times,← Deficit.times,← Graph37.plus,← Graph37.plus]
    exact sumLe _ _ (fun i => (z i).2.2.2.1)
  · change 288*sum (high G) + (-8)*sum (a G) + (15-H G)*sum (b G) +
      17*sum (outflow G) ≤ 2*sum e
    rw [← Deficit.times,← Deficit.times,← Deficit.times,← Deficit.times,← Deficit.times,← Graph37.plus,← Graph37.plus,← Graph37.plus]
    exact sumLe _ _ (fun i => (z i).2.2.2.2)
end NetDeficit
namespace Config
variable {K : Type} [Field K] [IsCharP K 0] (X : Config K)
theorem netSide (q m g w : Int) (q0 : 0 ≤ q) (q1 : q ≤ 36)
    (b : 2*m ≤ 36+q) (c : 36*q-q*q ≤ 2*g)
    (z : 0 ≤ w) (t : 4*q ≤ w+2*m) :
    let d := 36-q
    (17 ≤ d → 4*(36-d) ≤ g+2*w-4*q) ∧
    (d < 17 → (32-d)*d ≤ 2*(g+2*w-4*q)) := by
  dsimp only
  constructor
  · intro l
    have := Int.mul_nonneg q0 (show 0 ≤ 20-q by omega)
    grind
  · grind

theorem netGraph (r : K) (l : 1102 ≤ X.Q r) :
    69*(1332-X.Q r) ≤ 10*X.net r := by
  let f := fun a => ((X.requests a r).length:Int)
  let g := fun a => X.loss a r
  let q := fun a => X.q a r
  let e := fun a => 1*(1*g a+2*f a)+(-4)*q a
  have eq : X.net r = Graph37.sum e := by
    change X.net r = tot all (fun a => 1*(1*g a+2*f a)+(-4)*q a)
    rw [linearSum _ _ q,linearSum _ g f,net,tax,if_neg (by omega)]
    change 1*(1*X.G r+2*X.volume r+(-4)*X.Q r)+(-2)*0 = 1*(1*X.G r+2*X.volume r)+(-4)*X.Q r
    omega
  have z (i : V) := netSide _ _ _ _ (X.limits i r).2.1 (X.limits i r).2.2.1
    (X.limits i r).2.2.2 (X.localLoss i r) (by omega) (X.requestBound i r)
  rw [eq,← X.deficitSum]
  apply NetDeficit.estimate
  · intro i; rw [X.missD]; have := (X.limits i r).2.2.1; omega
  · intro i; rw [X.missD]; have := (X.limits i r).2.1; omega
  · intro i; rw [X.missD]; unfold e g f q; have := (z i).1; omega
  · intro i; rw [X.missD]; unfold e g f q; have := (z i).2; omega
  · rw [X.deficitSum]; have := (X.curveExtra r).2.1; omega
  · rw [X.deficitSum]; omega

theorem narrowNet (q t : Int) (sm : t ≤ 2360) (bd : 23*(q*(1332-q)) ≤ 2448*t)
    (h : 900 ≤ q) : 1102 ≤ q := by
  apply Classical.byContradiction; intro x
  have := Int.mul_nonneg (show 0 ≤ q-900 by omega) (show 0 ≤ 1102-q by omega)
  grind

theorem graphTotalNet (sm : X.T ≤ 2360) :
    91908*tot X.palette X.big + (-69)*(2*X.collisionCount) ≤ 10*tot X.palette X.net := by
  rw [← X.qTotal,← linearSum,← scale]
  apply mono
  intro r hr
  by_cases h : 900 ≤ X.Q r
  · have := X.netGraph r (narrowNet _ _ sm (X.radiusBudgetStrong r hr) h)
    rw [big,if_pos h]
    omega
  · have z := (netPiece _ _ _ _ (X.radiusBound r) (X.curveExtra r).2.2
      (Graph37.nonneg (fun a => ((X.requests a r).length:Int)) (fun a => Int.natCast_nonneg _))
      (X.netRow r)).2.2.1
    have := (X.curveExtra r).1
    change 2*X.Q r + (-2664)*(if 900 ≤ X.Q r then 1 else 0) ≤ 1*X.net r at z
    unfold net tax at z
    unfold big net tax
    rw [if_neg h] at z ⊢
    omega

theorem necessaryNet (bad : X.Counter) : 5217 ≤ X.collisionCount := by
  by_cases sm : X.collisionCount ≤ 5216
  · have bc : tot X.palette X.big ≤ tot X.palette X.major := by
      apply mono
      intro r _
      unfold big major
      split <;> split <;> omega
    have h := (Shadow37.Cube.witnesses X.cube 4 X.layer).2.1
    obtain ⟨_,eq,t,z⟩ := netRange _ _ _ _ _ _ _ _ h X.minorPrice.1 (X.netDual bad)
      X.netTotals X.lightCost sm bc (X.necessaryConcentration bad)
    have := X.graphTotalNet t
    omega
  omega

theorem bandCost :
    2106000*tot X.palette X.major+(-1866240)*tot X.palette X.big+
    (-180)*(2*X.collisionCount) ≤ 864*X.T := by
  unfold T
  rw [← X.qTotal,← linearSum,← Int.one_mul (tot X.palette (fun r => 2106000*X.major r + (-1866240)*X.big r)),
      ← linearSum,← scale]
  apply mono
  intro r _
  obtain ⟨l,u,g⟩ := X.curveExtra r
  have pos := Int.mul_nonneg l (show 0 ≤ 1332-X.Q r by omega)
  unfold major big
  by_cases h : 900 ≤ X.Q r
  · have := Int.mul_nonneg (show 0 ≤ X.Q r-900 by omega) (show 0 ≤ 1332-X.Q r by omega)
    rw [if_pos h,if_pos (by omega)]
    grind
  rw [if_neg h]
  split
  · have := Int.mul_nonneg (show 0 ≤ X.Q r-468 by omega) (show 0 ≤ 900-X.Q r by omega)
    grind
  · omega
theorem endRange (S H T A B C Z : Int) (J : Nat)
    (h : 0 ≤ H) (p : 0 ≤ A)
    (cost : 4568760+5*T+596*H+276*(J:Int) ≤ 896*S ∧
      4568760+5*Z ≤ 876*S+10*(8*B*H)-596*H-116*(J:Int))
    (bounds : Z ≤ T ∧ 4*T ≤ 5*Z+14*A ∧ 2*(2*S)+(-2664)*C ≤ 1*Z ∧
      2106000*B+(-1866240)*C+(-180)*(2*S) ≤ 1080*Z ∧
      4127760*B+1866240*C+(-4500)*(2*S)+6660*A ≤ 1080*Z)
    (light : 3116880*B + (-2340)*(2*S) + 6660*A ≤ 864*T) (band : 2106000*B+(-1866240)*C+(-180)*(2*S) ≤ 864*T) (sm : S ≤ 5217) (bc : C ≤ B) (lo : 5214 ≤ S) :
    B=8 ∧ C=8 ∧ T ≤ 2780 ∧ Z ≤ 1740 := by
  have upper (k : Int) (le : B ≤ k) : 8*B*H ≤ 8*k*H := by
    have := Int.mul_nonneg (show 0 ≤ 8*k-8*B by omega) h
    rw [Int.sub_mul] at this
    omega
  by_cases a : B ≤ 7
  · have := upper 7 a; omega
  by_cases b : B ≤ 8
  · have := upper 8 b
    have eq : C=8 := by omega
    subst C
    omega
  by_cases c : B ≤ 9
  · have := upper 9 c; by_cases h : C ≤ 7 <;> omega
  by_cases d : B ≤ 10
  · have := upper 10 d; by_cases h : C ≤ 7 <;> omega
  by_cases e : B ≤ 11
  · have := upper 11 e; by_cases h : C ≤ 7 <;> omega
  by_cases f : B ≤ 12
  · have := upper 12 f; by_cases h : C ≤ 7 <;> omega
  have := upper 13 (by omega)
  omega

theorem endpointNet (bad : X.Counter) (sm : X.collisionCount ≤ 5217) :
    X.denseRs.length = 8 ∧
    (∀ r ∈ X.palette, X.Q r ≤ 281 ∨ 1051 ≤ X.Q r) := by
  have bc : tot X.palette X.big ≤ tot X.palette X.major := by
    apply mono
    intro r _
    unfold big major
    split <;> split <;> omega
  have h := (Shadow37.Cube.witnesses X.cube 4 X.layer).2.1
  obtain ⟨b,_,t,_⟩ := endRange _ _ _ _ _ _ _ _ h X.minorPrice.1 (X.netDual bad)
    X.netTotals X.lightCost X.bandCost sm bc (X.necessaryConcentration bad)
  constructor
  · have := X.denseSize; omega
  · intro r hr
    have gap (q v : Int) (u : v ≤ 2780) (p : 23*(q*(1332-q)) ≤ 2448*v) :
        q ≤ 281 ∨ 1051 ≤ q := by
      by_cases i : q ≤ 281
      · exact Or.inl i
      by_cases j : 1051 ≤ q
      · exact Or.inr j
      have := Int.mul_nonneg (show 0 ≤ q-282 by omega) (show 0 ≤ 1050-q by omega)
      grind
    exact gap _ _ t (X.radiusBudgetStrong r hr)

theorem rainbowNet (small : X.collisionCount ≤ 5216) :
    ∃ ys : List V, ys.Nodup ∧ ys.length=5 ∧ ¬X.witness ys := by
  apply Classical.byContradiction
  intro n
  have bad : X.Counter := by
    intro ys nd sz
    exact Classical.byContradiction (fun h => n ⟨ys,nd,sz,h⟩)
  have := X.necessaryNet bad
  omega
#print axioms necessaryNet
theorem endpointSidesNet (bad : X.Counter) (sm : X.collisionCount ≤ 5217) :
    X.denseRs.Nodup ∧ X.denseRs.length = 8 ∧
    ∀ r ∈ X.palette, (r ∈ X.denseRs → 526 ≤ X.repeatedSides r) ∧
      (r ∉ X.denseRs → X.repeatedSides r ≤ 140) := by
  obtain ⟨len,sep⟩ := X.endpointNet bad sm
  refine ⟨(X.paletteSpec 0 0 0).1.sublist List.filter_sublist,len,?_⟩
  intro r hr
  have := sep r hr
  have eq := X.twiceSides r
  simp only [denseRs,List.mem_filter,testP,decide_eq_true_eq,hr,true_and]
  omega

#print axioms endpointSidesNet
#print axioms endpointNet
#print axioms rainbowNet
end Config
end
end Sites827
namespace Sites827
open HullLoss827 LinkSlots Plane827 Lean.Grind
noncomputable section
open Classical
set_option maxHeartbeats 3000000
namespace PeakDeficit
open Graph37
variable (G : Graph)
def high (i : V) : Int := if 14 ≤ G.d i then 1 else 0
def H := sum (high G)
def a (i : V) := high G i * G.d i
def b (i : V) := (1-high G i)*G.d i
def flow (i j : V) := (1-high G i)*G.edge i j*high G j
def outflow (i : V) := sum (flow G i)
def incoming (i : V) := sum (fun j => flow G j i)
theorem bit (i : V) : high G i=0 ∨ high G i=1 := by unfold high; split <;> simp

theorem sumLe (f g : V → Int) (h : ∀ i, f i ≤ g i) : sum f ≤ sum g :=
  mono all _ _ (fun i _ => h i)

theorem flowBounds (i : V) : 0 ≤ outflow G i ∧ outflow G i ≤ b G i ∧ outflow G i ≤ H G := by
  have e : b G i = sum (fun j => (1-high G i)*G.edge i j) :=
    (scale all (G.edge i) (1-high G i)).symm
  rw [e]
  have z (j : V) := G.binary i j
  unfold outflow H flow
  refine ⟨nonneg _ ?_,sumLe _ _ ?_,sumLe _ _ ?_⟩ <;> intro j <;>
    rcases bit G i with h|h <;> rcases bit G j with k|k <;> have := z j <;> grind

theorem flowIn (i : V) : a G i ≤ (H G-1)*high G i + incoming G i := by
  by_cases e : high G i = 0
  · have eq : (fun j => flow G j i) = fun _ => (0:Int) := by
      funext j; simp [flow,e]
    unfold incoming a
    rw [eq,e]
    have := nonneg (fun _ => (0:Int)) (fun _ => Int.le_refl _)
    rw [Int.zero_mul,Int.mul_zero,Int.zero_add]; exact this
  have one := (bit G i).resolve_left e
  have u := sumLe (G.edge i)
    (fun j => (if i=j then high G j-1 else high G j)+flow G j i) (by
      intro j
      by_cases h : i=j
      · subst j; simp [one,flow,G.loopless]
      have := G.binary i j
      rw [if_neg h,flow,G.symm j i,one]
      rcases bit G j with k|k <;> grind)
  rw [Graph37.plus,diag] at u
  rw [a,one,Int.one_mul,Int.mul_one]
  exact u

theorem scalar (d h c e : Int) (lo : 0 ≤ d) (hi : d ≤ 36)
    (single : d=1 → 43 ≤ 2*e) (p : 14 ≤ d → 4*(36-d) ≤ e) (q : d < 14 → (32-d)*d ≤ 2*e)
    (hc : 0 ≤ c) (ch : c ≤ h) (cd : c ≤ ((1:Int)-(if 14 ≤ d then (1:Int) else 0))*d) :
    let i : Int := if 14 ≤ d then 1 else 0
    14*i ≤ i*d ∧ i*d ≤ 36*i ∧ 0 ≤ (1-i)*d ∧
    288*i + (-8)*(i*d)+19*((1-i)*d) ≤ 2*e ∧
    288*i + (-8)*(i*d)+(19-h)*((1-i)*d)+13*c ≤ 2*e ∧
    (h=1 → 288*i + (-8)*(i*d)+17*((1-i)*d)+26*c ≤ 2*e) := by
  dsimp only
  split
  next => grind
  next =>
    have ll : c ≤ d := by split at cd <;> omega
    have u := Int.mul_nonneg (show 0 ≤ 13-d by omega) (show 0 ≤ d-c by omega)
    have v := Int.mul_nonneg (show 0 ≤ h-c by omega) lo
    have := Int.mul_nonneg (show 0 ≤ 13-d by omega) lo
    have spec : h=1 → 17*d+26*c ≤ 2*e := by
      intro one
      by_cases sm : d ≤ 1
      · have : d=0 ∨ d=1 := by omega
        grind
      have := Int.mul_nonneg (show 0 ≤ d-2 by omega) (show 0 ≤ 13-d by omega)
      grind
    grind

theorem finish (h x y c t : Int) (hn : 0 ≤ h) (xs : 14*h ≤ x) (xu : x ≤ 36*h)
    (yn : 0 ≤ y) (l : 0 ≤ x+y) (u : x+y ≤ 184)
    (cy : c ≤ y) (xc : x ≤ (h-1)*h+c)
    (s : 288*h+(-8)*x+19*y ≤ 2*t)
    (w : 288*h+(-8)*x+(19-h)*y+13*c ≤ 2*t)
    (one : h=1 → 288*h+(-8)*x+17*y+26*c ≤ 2*t) :
    ((x+y ≤ 120 → 19*(x+y) ≤ 2*t ∨ 11*(x+y)+538 ≤ 2*t) ∧
     (120 < x+y → 739*(x+y) ≤ 100*t ∨ 21*(x+y)+1504 ≤ 4*t)) := by
  have splitH : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 ∨ h=7 ∨ h=8 ∨ h=9 ∨
      h=10 ∨ h=11 ∨ h=12 ∨ h=13 := by omega
  rcases splitH with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst_vars <;> omega
theorem estimate (e : V → Int) (lo : ∀ i, 0 ≤ G.d i) (hi : ∀ i, G.d i ≤ 36)
    (single : ∀ i, G.d i=1 → 43 ≤ 2*e i)
    (p : ∀ i, 14 ≤ G.d i → 4*(36-G.d i) ≤ e i)
    (q : ∀ i, G.d i < 14 → (32-G.d i)*G.d i ≤ 2*e i)
    (l : 0 ≤ sum G.d) (u : sum G.d ≤ 184) :
    (sum G.d ≤ 120 → 19*sum G.d ≤ 2*sum e ∨ 11*sum G.d+538 ≤ 2*sum e) ∧
    (120 < sum G.d → 739*sum G.d ≤ 100*sum e ∨ 21*sum G.d+1504 ≤ 4*sum e) := by
  have eq : sum G.d = sum (a G)+sum (b G) := by
    rw [← Graph37.plus]
    apply congrArg sum
    funext i; unfold a b; grind
  have z (i : V) := scalar _ _ _ _ (lo i) (hi i) (single i) (p i) (q i)
    (flowBounds G i).1 (flowBounds G i).2.2 (flowBounds G i).2.1
  rw [eq] at l u ⊢
  apply finish (H G) _ _ (sum (outflow G))
  · exact nonneg _ (fun i => by rcases bit G i with h|h <;> omega)
  · rw [H,← Deficit.times]; exact sumLe _ _ (fun i => (z i).1)
  · rw [H,← Deficit.times]; exact sumLe _ _ (fun i => (z i).2.1)
  · exact nonneg _ (fun i => (z i).2.2.1)
  · exact l
  · exact u
  · exact sumLe _ _ (fun i => (flowBounds G i).2.1)
  · have t := sumLe _ _ (flowIn G)
    rw [Graph37.plus,Deficit.times] at t
    have same : sum (incoming G) = sum (outflow G) := (Graph37.swap (flow G)).symm
    rw [same] at t
    exact t
  · unfold H
    rw [← Deficit.times,← Deficit.times,← Deficit.times,← Deficit.times,← Graph37.plus,← Graph37.plus]
    exact sumLe _ _ (fun i => (z i).2.2.2.1)
  · change 288*sum (high G) + (-8)*sum (a G) + (19-H G)*sum (b G) +
      13*sum (outflow G) ≤ 2*sum e
    rw [← Deficit.times,← Deficit.times,← Deficit.times,← Deficit.times,← Deficit.times,← Graph37.plus,← Graph37.plus,← Graph37.plus]
    exact sumLe _ _ (fun i => (z i).2.2.2.2.1)
  · intro one
    unfold H
    rw [← Deficit.times,← Deficit.times,← Deficit.times,← Deficit.times,← Deficit.times,← Graph37.plus,← Graph37.plus,← Graph37.plus]
    exact sumLe _ _ (fun i => (z i).2.2.2.2.2 one)
end PeakDeficit
namespace Config
variable {K : Type} [Field K] [IsCharP K 0] (X : Config K)
theorem pointPeak (q m g w : Int) (qm : q ≤ m) (pool : 34*m+36*q-2*(m*(m-1)) ≤ g) (q0 : 0 ≤ q) (q1 : q ≤ 36)
    (b : 2*m ≤ 36+q) (c : 36*q-q*q ≤ 2*g)
    (z : 0 ≤ w) (t : 4*q ≤ w+2*m) :
    let d := 36-q
    (d=1 → 43 ≤ 2*(g+2*w-4*q)) ∧ (14 ≤ d → 4*(36-d) ≤ g+2*w-4*q) ∧
    (d < 14 → (32-d)*d ≤ 2*(g+2*w-4*q)) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro h
    have eq : q=35 := by omega
    subst q; have em : m=35 := by omega
    subst m; omega
  · have := (sideNum q m g w q0 q1 b c z t).1
    omega
  · grind

theorem peakGraph (r : K) (l : 1148 ≤ X.Q r) :
    let d := 1332-X.Q r
    (d ≤ 120 → 19*d ≤ 2*X.net r ∨ 11*d+538 ≤ 2*X.net r) ∧
    (120 < d → 739*d ≤ 100*X.net r ∨ 21*d+1504 ≤ 4*X.net r) := by
  dsimp only
  let f := fun a => ((X.requests a r).length:Int)
  let g := fun a => X.loss a r
  let q := fun a => X.q a r
  let e := fun a => 1*(1*g a+2*f a)+(-4)*q a
  have eq : X.net r = Graph37.sum e := by
    change X.net r = tot all (fun a => 1*(1*g a+2*f a)+(-4)*q a)
    rw [linearSum _ _ q,linearSum _ g f,net,tax,if_neg (by omega)]
    change 1*(1*X.G r+2*X.volume r+(-4)*X.Q r)+(-2)*0 = 1*(1*X.G r+2*X.volume r)+(-4)*X.Q r
    omega
  have qm (a : V) : X.q a r ≤ X.m a r := by
    have w := (bin (ns a) (X.degree a r) (fun i _ => X.cap a i r)).1
    have h := X.handshake a r
    unfold Config.q; unfold num at *; omega
  have z (i : V) := pointPeak _ _ (X.loss i r) _ (qm i) (by have := X.poolBound i r; unfold loss; omega) (X.limits i r).2.1 (X.limits i r).2.2.1
    (X.limits i r).2.2.2 (X.localLoss i r) (by omega) (X.requestBound i r)
  rw [eq,← X.deficitSum]
  apply PeakDeficit.estimate
  · intro i; rw [X.missD]; have := (X.limits i r).2.2.1; omega
  · intro i; rw [X.missD]; have := (X.limits i r).2.1; omega
  · intro i; rw [X.missD]; unfold e g f q; have := (z i).1; omega
  · intro i; rw [X.missD]; unfold e g f q; have := (z i).2.1; omega
  · intro i; rw [X.missD]; unfold e g f q; have := (z i).2.2; omega
  · rw [X.deficitSum]; have := (X.curveExtra r).2.1; omega
  · rw [X.deficitSum]; omega

def defectMass (r : K) := 1*(1332*X.major r + (-1)*X.Q r)+1*X.minor r

theorem defectMassTotal : tot X.palette X.defectMass =
    1332*tot X.palette X.major-2*X.collisionCount+tot X.palette X.minor := by
  unfold defectMass
  rw [linearSum _ _ X.minor, linearSum _ X.major X.Q,X.qTotal]
  omega

theorem rowShortfall (r : K) : 3*X.Q r ≤ X.volume r + 1332 := by
  let f := fun a => ((X.requests a r).length:Int)
  let q := fun a => X.q a r
  have t := boundedSum all (fun a => 3*q a + (-1)*f a) 36 (by
    intro a
    have := X.requestBound a r
    have := (X.limits a r).2.2.2
    unfold q f; omega)
  rw [linearSum _ q f,show all.length=37 from List.length_finRange] at t
  change 3*X.Q r+(-1)*X.volume r ≤ _ at t
  omega

theorem ratesAux (q g m t : Int) (h : 0 ≤ q ∧ q ≤ 1332 ∧ q*(1332-q) ≤ 144*g)
    (v : 5*(q*(1332-q)) ≤ 864*t)
    (w : t = g+m-2*q ∧ m ≤ 2*q ∧ 12*q ≤ g+6*m)
    (b : 3*q ≤ m + 1332) (s : q ≤ 281 ∨ 1051 ≤ q) :
    let a := if q < 468 then q else 0
    let d := 1*(1332*(if 468 ≤ q then 1 else 0) + (-1)*q)+1*a
    let z := 1*(1*g+2*m+(-4)*q)+(-2)*(if q < 468 then m else 0)
    0 ≤ d ∧ t ≤ z+(1*d+4*a) ∧ 486*d+328*a ≤ 100*z ∧ (q < 468 → 328*a ≤ 100*z) := by
  dsimp only
  obtain ⟨l,u,gq⟩ := h
  rcases s with s|s
  · have := Int.mul_nonneg l (show 0 ≤ 281-q by omega)
    rw [if_pos (show q < 468 by omega),if_neg (by omega),if_pos (by omega)]
    grind
  · have := Int.mul_nonneg (show 0 ≤ q-1051 by omega) (show 0 ≤ 1332-q by omega)
    rw [if_neg (show ¬ q < 468 by omega),if_pos (by omega),if_neg (by omega)]
    grind

theorem rates (r : K) (s : X.Q r ≤ 281 ∨ 1051 ≤ X.Q r) :
    0 ≤ X.defectMass r ∧ X.extra r ≤ X.net r+(1*X.defectMass r+4*X.minor r) ∧
    486*X.defectMass r+328*X.minor r ≤ 100*X.net r ∧
    (X.Q r < 468 → 328*X.minor r ≤ 100*X.net r) :=
  ratesAux _ _ _ _ (X.radiusBound r) (X.curveExtra r).2.2 (X.netRow r) (X.rowShortfall r) s

theorem bridge (bad : X.Counter) (sm : X.collisionCount ≤ 5217) :
    let a := tot X.palette X.minor
    let z := tot X.palette X.net
    let d := tot X.palette X.defectMass
    d=222+a ∧ X.T ≤ z+d+4*a ∧ 486*d+328*a ≤ 100*z ∧ z ≤ 1740 := by
  obtain ⟨len,sep⟩ := X.endpointNet bad sm
  have bc : tot X.palette X.big ≤ tot X.palette X.major := by
    apply mono
    intro r _
    unfold big major
    split <;> split <;> omega
  have h := (Shadow37.Cube.witnesses X.cube 4 X.layer).2.1
  obtain ⟨b,_,_,z⟩ := endRange _ _ _ _ _ _ _ _ h X.minorPrice.1 (X.netDual bad)
    X.netTotals X.lightCost X.bandCost sm bc (X.necessaryConcentration bad)
  have y := mono X.palette (fun r => 486*X.defectMass r+328*X.minor r)
    (fun r => 100*X.net r) (fun r hr => (X.rates r (sep r hr)).2.2.1)
  rw [linearSum _ X.defectMass X.minor,scale] at y
  have := X.defectMassTotal
  have := X.necessaryNet bad
  dsimp only
  refine ⟨by omega,?_,y,z⟩
  have v := mono X.palette X.extra (fun r => 1*X.net r+1*(1*X.defectMass r+4*X.minor r))
    (fun r hr => by simp only [Int.one_mul]; simpa only [Int.one_mul] using (X.rates r (sep r hr)).2.1)
  rw [linearSum _ X.net _,linearSum _ X.defectMass X.minor] at v
  unfold T; omega

theorem bandLimit (q v : Int) (s : q ≤ 281 ∨ 1051 ≤ q)
    (p : 23*(q*(1332-q)) ≤ 2448*v) :
    (v ≤ 2380 → q ≤ 281 ∨ 1102 ≤ q) ∧ (v ≤ 1980 → q ≤ 281 ∨ 1148 ≤ q) := by
  rcases s with h|h
  · omega
  constructor
  · intro l
    by_cases k : q ≥ 1102
    · omega
    have := Int.mul_nonneg (show 0 ≤ q-1051 by omega) (show 0 ≤ 1101-q by omega)
    grind
  · intro l
    by_cases k : q ≥ 1148
    · omega
    have := Int.mul_nonneg (show 0 ≤ q-1051 by omega) (show 0 ≤ 1147-q by omega)
    grind

theorem capPeak (T A D Z H : Int) (J : Nat)
    (b : D=222+A ∧ T ≤ Z+D+4*A ∧ 486*D+328*A ≤ 100*Z ∧ Z ≤ 1740)
    (p : 690*D+328*A ≤ 100*Z) (a : 0 ≤ A) (zt : Z ≤ T)
    (cost : 4568760+5*T+596*H+276*(J:Int) ≤ 896*5217 ∧
      4568760+5*Z ≤ 876*5217+10*(8*8*H)-596*H-116*(J:Int)) :
    T ≤ 1980 ∧ Z ≤ 1702 ∧ 222 ≤ D ∧ D ≤ 240 := by
  by_cases k : H ≤ 163 <;> by_cases i : H ≤ 160 <;> omega

theorem peakLimits (bad : X.Counter) (sm : X.collisionCount ≤ 5217) :
    X.T ≤ 1980 ∧ tot X.palette X.net ≤ 1702 ∧
    222 ≤ tot X.palette X.defectMass ∧ tot X.palette X.defectMass ≤ 240 := by
  have b := X.bridge bad sm
  have t : X.T ≤ 2380 := by omega
  obtain ⟨len,sep⟩ := X.endpointNet bad sm
  have y := mono X.palette (fun r => 690*X.defectMass r+328*X.minor r)
    (fun r => 100*X.net r) (by
      intro r hr
      rcases (bandLimit _ _ (sep r hr) (X.radiusBudgetStrong r hr)).1 t with h|h
      · have v := (X.rates r (sep r hr)).2.2.2 (by omega)
        have eq : X.defectMass r=0 := by
          unfold defectMass major minor
          rw [if_neg (by omega),if_pos (by omega)]; omega
        omega
      · have v := X.netGraph r h
        unfold defectMass major minor
        rw [if_pos (by omega),if_neg (by omega)]; omega)
  rw [linearSum _ X.defectMass X.minor,scale] at y
  have cost := X.netDual bad
  have eq : tot X.palette X.major = 8 := by rw [← X.denseSize,len]; rfl
  have s : X.collisionCount = 5217 := by have := X.necessaryNet bad; omega
  rw [eq,s] at cost
  exact capPeak _ _ _ _ _ _ b y X.minorPrice.1 X.netTotals.1 cost

def bandRule (d z : Int) :=
  0 ≤ d ∧ (d ≤ 120 → 19*d ≤ 2*z ∨ 11*d+538 ≤ 2*z) ∧
  (120 < d → d ≤ 184 ∧ (739*d ≤ 100*z ∨ 21*d+1504 ≤ 4*z))

theorem aggregatePeak {α : Type} (xs : List α) (d z : α → Int)
    (h : ∀ i ∈ xs, bandRule (d i) (z i))
    (l : 222 ≤ tot xs d) (u : tot xs d ≤ 240) : 1702 < tot xs z := by
  have zero (ys : List α) : tot ys (fun _ => 0) = 0 := by
    induction ys <;> simp_all [tot]
  have small (ys : List α) (s : ∀ i ∈ ys, bandRule (d i) (z i) ∧ d i ≤ 120) :
      0 ≤ tot ys d ∧ (19*tot ys d ≤ 2*tot ys z ∨ 11*tot ys d+538 ≤ 2*tot ys z) := by
    induction ys with
    | nil => simp [tot]
    | cons i ys ih =>
      have m := s i (by simp)
      have := m.1.2.1 m.2
      have := m.1.1
      have w := ih (fun j hj => s j (by simp [hj]))
      simp only [tot,List.map_cons,List.sum_cons] at *
      omega
  by_cases ex : ∃ i ∈ xs, 120 < d i
  · obtain ⟨i,hi,lt⟩ := ex
    have big := (h i hi).2.2 lt
    have splitSum (f : α → Int) : tot xs f = f i+tot (xs.erase i) f := by
      rw [permSum _ _ f (List.perm_cons_erase hi)]
      simp [tot]
    rw [splitSum d] at l u
    rw [splitSum z]
    have w := small (xs.erase i) (by
      intro j hj
      refine ⟨h j (List.mem_of_mem_erase hj),?_⟩
      have k := permSum _ _ d (List.perm_cons_erase hj)
      have nn : 0 ≤ tot ((xs.erase i).erase j) d := by
        rw [← zero ((xs.erase i).erase j)]
        exact mono _ _ _ (fun a ha => (h a (List.mem_of_mem_erase (List.mem_of_mem_erase ha))).1)
      simp only [tot,List.map_cons,List.sum_cons] at *
      omega)
    omega
  · have v := mono xs (fun i => 77*d i) (fun i => 10*z i) (by
      intro i hi
      have le : d i ≤ 120 := by
        apply Int.le_of_not_gt; intro k; exact ex ⟨i,hi,k⟩
      have := (h i hi).2.1 le
      have := (h i hi).1
      omega)
    rw [scale,scale] at v
    omega

theorem necessaryPeak (bad : X.Counter) : 5218 ≤ X.collisionCount := by
  by_cases sm : X.collisionCount ≤ 5217
  · obtain ⟨t,z,l,u⟩ := X.peakLimits bad sm
    have v := aggregatePeak X.palette X.defectMass X.net (by
      intro r hr
      have s := (X.endpointNet bad sm).2 r hr
      have p := X.rates r s
      refine ⟨p.1,?_⟩
      rcases (bandLimit _ _ s (X.radiusBudgetStrong r hr)).2 t with h|h
      · have := p.2.2.1
        have := (X.curveExtra r).1
        unfold defectMass major minor at *
        rw [if_neg (show ¬468 ≤ X.Q r by omega),if_pos (show X.Q r < 468 by omega)] at *
        omega
      · have v := X.peakGraph r h
        have eq : X.defectMass r=1332-X.Q r := by
          unfold defectMass major minor
          rw [if_pos (by omega),if_neg (by omega)]; omega
        rw [eq]
        exact ⟨v.1,fun k => ⟨by omega,v.2 k⟩⟩) l u
    omega
  omega

theorem rainbowPeak (small : X.collisionCount ≤ 5217) :
    ∃ ys : List V, ys.Nodup ∧ ys.length=5 ∧ ¬X.witness ys := by
  apply Classical.byContradiction
  intro n
  have bad : X.Counter := by
    intro ys nd sz
    exact Classical.byContradiction (fun h => n ⟨ys,nd,sz,h⟩)
  have := X.necessaryPeak bad
  omega

def middle (r : K) : Int := if 644 ≤ X.Q r then 1 else 0
theorem splitMid (q g m t : Int) (h : 0 ≤ q ∧ q ≤ 1332 ∧ q*(1332-q) ≤ 144*g)
    (v : 5*(q*(1332-q)) ≤ 864*t)
    (w : t = g+m-2*q ∧ m ≤ 2*q ∧ 12*q ≤ g+6*m) :
    let b : Int := if 468 ≤ q then 1 else 0
    let j : Int := if 644 ≤ q then 1 else 0
    let c : Int := if 900 ≤ q then 1 else 0
    let z := 1*(1*g+2*m+(-4)*q)+(-2)*(if q < 468 then m else 0)
    1506960*b+(-2972160)*j+1100*q ≤ 1080*z ∧
    2517840*b+380160*j+(-1486080)*c+(-1060)*q ≤ 1080*z := by
  dsimp only
  obtain ⟨l,u,gq⟩ := h
  have pos := Int.mul_nonneg l (show 0 ≤ 1332-q by omega)
  by_cases i : q < 468
  · have := Int.mul_nonneg l (show 0 ≤ 468-q by omega)
    rw [if_pos i,if_neg (show ¬468 ≤ q by omega),if_neg (show ¬644 ≤ q by omega),if_neg (show ¬900 ≤ q by omega)]
    grind
  rw [if_neg i,if_pos (show 468 ≤ q by omega)]
  by_cases k : 644 ≤ q
  · rw [if_pos k]
    by_cases j : 900 ≤ q
    · rw [if_pos j]
      have := Int.mul_nonneg (show 0 ≤ q-900 by omega) (show 0 ≤ 1332-q by omega)
      grind
    · rw [if_neg j]
      have := Int.mul_nonneg (show 0 ≤ q-644 by omega) (show 0 ≤ 900-q by omega)
      grind
  · rw [if_neg k,if_neg (by omega)]
    have := Int.mul_nonneg (show 0 ≤ q-468 by omega) (show 0 ≤ 644-q by omega)
    grind

theorem middleSum :
    1506960*tot X.palette X.major+(-2972160)*tot X.palette X.middle+1100*(2*X.collisionCount) ≤ 1080*tot X.palette X.net ∧
    2517840*tot X.palette X.major+380160*tot X.palette X.middle+(-1486080)*tot X.palette X.big+(-1060)*(2*X.collisionCount) ≤ 1080*tot X.palette X.net := by
  have row (r : K) := splitMid _ _ _ _ (X.radiusBound r) (X.curveExtra r).2.2 (X.netRow r)
  rw [← X.qTotal]
  constructor
  · rw [← linearSum,← Int.one_mul (tot X.palette (fun r => 1506960*X.major r + (-2972160)*X.middle r)),
      ← linearSum,← scale]
    apply mono
    intro r _
    rw [Int.one_mul]
    exact (row r).1
  · rw [← linearSum,← Int.one_mul (tot X.palette (fun r => 2517840*X.major r + 380160*X.middle r)),
      ← linearSum,← Int.one_mul (tot X.palette (fun r => 1*(2517840*X.major r + 380160*X.middle r) + (-1486080)*X.big r)),
      ← linearSum,← scale]
    apply mono
    intro r _
    simp only [Int.one_mul]
    exact (row r).2

theorem rangePeak (S H T A B C Z F : Int) (J : Nat)
    (h : 0 ≤ H) (p : 0 ≤ A)
    (cost : 4568760+5*T+596*H+276*(J:Int) ≤ 896*S ∧
      4568760+5*Z ≤ 876*S+10*(8*B*H)-596*H-116*(J:Int))
    (bounds : Z ≤ T ∧ 4*T ≤ 5*Z+14*A ∧ 2*(2*S)+(-2664)*C ≤ 1*Z ∧
      2106000*B+(-1866240)*C+(-180)*(2*S) ≤ 1080*Z ∧
      4127760*B+1866240*C+(-4500)*(2*S)+6660*A ≤ 1080*Z)
    (light : 3116880*B + (-2340)*(2*S) + 6660*A ≤ 864*T) (band : 2106000*B+(-1866240)*C+(-180)*(2*S) ≤ 864*T) (mid : 1506960*B+(-2972160)*F+1100*(2*S) ≤ 1080*Z ∧
    2517840*B+380160*F+(-1486080)*C+(-1060)*(2*S) ≤ 1080*Z) (sm : S ≤ 5218) (bc : C ≤ B) (lo : 5214 ≤ S) :
    B=8 ∧ C=8 ∧ Z ≤ 1890 := by
  have upper (k : Int) (le : B ≤ k) : 8*B*H ≤ 8*k*H := by
    have := Int.mul_nonneg (show 0 ≤ 8*k-8*B by omega) h
    rw [Int.sub_mul] at this
    omega
  by_cases a : B ≤ 7
  · have := upper 7 a; omega
  by_cases b : B ≤ 8
  · have := upper 8 b
    have eq : C=8 := by omega
    subst C
    omega
  by_cases c : B ≤ 9
  · have := upper 9 c; by_cases h : C ≤ 7 <;> by_cases j : F ≤ 7 <;> omega
  by_cases d : B ≤ 10
  · have := upper 10 d; by_cases h : C ≤ 7 <;> omega
  by_cases e : B ≤ 11
  · have := upper 11 e; by_cases h : C ≤ 7 <;> omega
  by_cases f : B ≤ 12
  · have := upper 12 f; by_cases h : C ≤ 7 <;> omega
  have := upper 13 (by omega)
  omega

theorem slackAt {α : Type} (xs : List α) (f g : α → Int)
    (h : ∀ i ∈ xs, f i ≤ g i) (i : α) (hi : i ∈ xs) :
    tot xs f + g i ≤ tot xs g + f i := by
  have splitSum (v : α → Int) : tot xs v = v i + tot (xs.erase i) v := by
    rw [permSum _ _ v (List.perm_cons_erase hi)]
    simp [tot]
  have := mono (xs.erase i) f g (fun j hj => h j (List.mem_of_mem_erase hj))
  rw [splitSum f,splitSum g]
  omega

theorem entryPeak (bad : X.Counter) (sm : X.collisionCount ≤ 5218) :
    tot X.palette X.major = 8 ∧ tot X.palette X.net ≤ 1890 ∧
    tot X.palette X.defectMass = 220+tot X.palette X.minor ∧
    ∀ r ∈ X.palette, X.Q r < 468 ∨ 900 ≤ X.Q r := by
  have bc (r : K) (_ : r ∈ X.palette) : X.big r ≤ X.major r := by
    unfold big major; split <;> split <;> omega
  have h := (Shadow37.Cube.witnesses X.cube 4 X.layer).2.1
  obtain ⟨b,c,z⟩ := rangePeak _ _ _ _ _ _ _ _ _ h X.minorPrice.1 (X.netDual bad)
    X.netTotals X.lightCost X.bandCost X.middleSum sm (mono _ _ _ bc) (X.necessaryConcentration bad)
  refine ⟨b,z,?_,?_⟩
  · have := X.defectMassTotal
    have := X.necessaryPeak bad
    omega
  · intro r hr
    have t := slackAt _ _ _ bc r hr
    rw [b,c] at t
    unfold big major at t
    split at t <;> split at t <;> omega

theorem basePeak (q g m t : Int) (h : 0 ≤ q ∧ q ≤ 1332 ∧ q*(1332-q) ≤ 144*g)
    (v : 5*(q*(1332-q)) ≤ 864*t)
    (w : t = g+m-2*q ∧ m ≤ 2*q ∧ 12*q ≤ g+6*m)
    (b : 3*q ≤ m + 1332) (s : q < 468 ∨ 900 ≤ q) (u : q ≤ 1326)
    (cost : 1248 ≤ q → 8*(1332-q)+48 ≤ t) :
    let a := if q < 468 then q else 0
    let j : Int := if 468 ≤ q then 1 else 0
    let d := 1*(1332*j + (-1)*q)+1*a
    let z := 1*(1*g+2*m+(-4)*q)+(-2)*(if q < 468 then m else 0)
    6*j ≤ d ∧ 90*j+2*a ≤ z ∧ (230 < d → 1170 ≤ z ∧ a=0) ∧
    (d ≤ 19 → 7*d+48*j ≤ z) := by
  dsimp only
  obtain ⟨l,_,gq⟩ := h
  rcases s with s|s
  · have := Int.mul_nonneg l (show 0 ≤ 468-q by omega)
    rw [if_pos s,if_neg (by omega),if_pos s]
    grind
  rw [if_neg (show ¬ q < 468 by omega),if_pos (by omega),if_neg (by omega)]
  by_cases k : 1248 ≤ q
  · have := cost k; omega
  by_cases p : q ≤ 1101
  · have := Int.mul_nonneg (show 0 ≤ q-900 by omega) (show 0 ≤ 1101-q by omega)
    grind
  · have := Int.mul_nonneg (show 0 ≤ q-900 by omega) (show 0 ≤ 1248-q by omega)
    grind

def steep (r : K) : Int := if 184 < X.defectMass r then 1 else 0

theorem summit (bad : X.Counter) (sm : X.collisionCount ≤ 5218)
    (cap : ∀ r ∈ X.palette, X.Q r ≤ 1326) : False := by
  obtain ⟨b,z,d,s⟩ := X.entryPeak bad sm
  have row (r : K) (hr : r ∈ X.palette) :
      6*X.major r ≤ X.defectMass r ∧ 90*X.major r+2*X.minor r ≤ X.net r ∧
      (230 < X.defectMass r → 1170 ≤ X.net r ∧ X.minor r=0) ∧
      (X.defectMass r ≤ 19 → 7*X.defectMass r+48*X.major r ≤ X.net r) :=
    basePeak _ _ _ _ (X.radiusBound r) (X.curveExtra r).2.2 (X.netRow r) (X.rowShortfall r)
      (s r hr) (cap r hr) (fun k => (X.smallCost r k (by have := cap r hr; omega)).1)
  have lim (r : K) (hr : r ∈ X.palette) : X.defectMass r ≤ 230 := by
    have j := slackAt X.palette (fun i => 6*X.major i) X.defectMass
      (fun i hi => (row i hi).1) r hr
    have k := slackAt X.palette (fun i => 90*X.major i+2*X.minor i) X.net
      (fun i hi => (row i hi).2.1) r hr
    rw [scale,b] at j
    rw [linearSum _ X.major X.minor,b] at k
    have := (row r hr).2.2.1
    have : X.major r ≤ 1 := by unfold major; split <;> omega
    omega
  have charge (r : K) (hr : r ∈ X.palette) :
      6*X.major r+179*X.steep r ≤ X.defectMass r ∧
      1*(69*X.defectMass r+480*X.major r)+(-480)*X.steep r ≤ 10*X.net r := by
    have v := lim r hr
    have a := (row r hr).1
    have f := (row r hr).2.2.2
    unfold steep
    rcases s r hr with k|k
    · have j : X.major r = 0 := by unfold major; rw [if_neg (by omega)]
      have eq : X.defectMass r=0 := by
        unfold defectMass minor; rw [j,if_pos k]; omega
      split <;> omega
    have j : X.major r = 1 := by unfold major; rw [if_pos (by omega)]
    have eq : X.defectMass r=1332-X.Q r := by
      unfold defectMass minor; rw [j,if_neg (by omega)]; omega
    split
    · have := X.netGraph r (by omega)
      omega
    · have := X.peakGraph r (by omega)
      omega
  have i := mono X.palette _ _ (fun r hr => (charge r hr).1)
  have j := mono X.palette _ _ (fun r hr => (charge r hr).2)
  rw [linearSum _ X.major X.steep,b] at i
  rw [linearSum _ _ X.steep,linearSum _ X.defectMass X.major,b,scale] at j
  have := X.minorPrice.1
  omega
theorem belowFull (r : K) (u : X.Q r < 1332) :
    X.repeatedSides r ≤ 663 := by
  have d := X.twiceSides r
  by_cases sm : X.Q r ≤ 1326
  · omega
  have row (a : V) : tot all (X.degree a r) = 2*X.q a r := by
    have eq : X.degree a r = fun b => 2*(X.repeated r).edge a b := by
      funext b
      have n : X.degree a r b ≠ 1 := fun e => sm (X.singlesForce e)
      have := X.cap a b r
      simp only [repeated]
      split <;> omega
    rw [eq,scale]
    exact congrArg (fun z : Int => 2*z) (X.repDegree a r)
  obtain ⟨n,h⟩ := X.triangleFactor r
  rw [Fan.equalSum all _ (fun a => 2*X.q a r) (fun a _ => row a),scale] at h
  change 2*X.Q r=3*n at h
  omega

theorem universalPeak (bad : X.Counter) (sm : X.collisionCount ≤ 5218) :
    X.denseRs.length=8 ∧ ∃ r ∈ X.palette, X.repeatedSides r = 666 := by
  constructor
  · have eq := X.denseSize
    rw [(X.entryPeak bad sm).1] at eq
    exact Int.ofNat_inj.mp eq
  · apply Classical.byContradiction
    intro no
    apply X.summit bad sm
    intro r hr
    have ne : X.repeatedSides r ≠ 666 := fun h => no ⟨r,hr,h⟩
    have := X.twiceSides r
    have := (X.curveExtra r).2.1
    have := X.belowFull r (by omega)
    omega

theorem ordinaryPeak (ordinary : Ordinary37 K) (bad : X.Counter) :
    5219 ≤ X.collisionCount := by
  apply Int.le_of_not_gt
  intro sm
  exact X.summit bad (by omega) (fun r _ => by
    have := X.atLeastThreeMissing ordinary r
    have := X.twiceSides r
    omega)

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem unitPeak (root : ∀ t : K, 0 < t → ∃ s, s*s=t) (unit : Unit37 K) :
    (X.Counter → 5219 ≤ X.collisionCount) ∧
    (X.collisionCount ≤ 5218 → ∃ ys : List V, ys.Nodup ∧ ys.length=5 ∧ ¬X.witness ys) := by
  have h := X.ordinaryPeak (unitToOrdinary root unit)
  refine ⟨h,?_⟩
  intro small
  apply Classical.byContradiction
  intro n
  have bad : X.Counter := by
    intro ys nd sz
    exact Classical.byContradiction (fun u => n ⟨ys,nd,sz,u⟩)
  have := h bad
  omega

#print axioms necessaryPeak
#print axioms rainbowPeak
#print axioms universalPeak
#print axioms ordinaryPeak
#print axioms unitPeak
end Config
end
end Sites827
namespace Sites827
open HullLoss827 LinkSlots Plane827 Lean.Grind
noncomputable section
open Classical
set_option maxHeartbeats 1500000

/-- Each cut tests the squared signed cotangent. -/
inductive Cuts (K : Type) where
  | leaf
  | fork (test : K → Prop) (yes no : Cuts K)

namespace Cuts
variable {K : Type}
def deepen (t : Cuts K) (u : Cuts K) : Cuts K :=
  match t with
  | leaf => u
  | fork p l r => fork p (l.deepen u) (r.deepen u)
end Cuts

namespace Config
variable {K : Type} [Field K] [IsCharP K 0] (X : Config K)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

def tally (a b : V) (P : K → Prop) :=
  num all (fun c => good a b c ∧ P (X.cot a b c))

def bins (a b : V) (P : K → Prop) : Cuts K → Int
  | .leaf => min (X.tally a b (fun t => P (t*t) ∧ 0 < t))
                 (X.tally a b (fun t => P (t*t) ∧ t < 0))
  | .fork test l r =>
    bins a b (fun x => P x ∧ test x) l + bins a b (fun x => P x ∧ ¬test x) r

omit [IsCharP K 0] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem tallyOr (a b : V) (p q : K → Prop) :
    X.tally a b (fun x => p x ∨ q x) ≤ X.tally a b p + X.tally a b q := by
  unfold tally
  rw [numTot,numTot,numTot]
  have plus (f g : V → Int) : tot all f + tot all g = tot all (fun i => f i+g i) := (Graph37.plus f g).symm
  rw [plus]
  apply mono
  intro c _
  grind

omit [IsCharP K 0] in
/-- A union of the smaller sign classes meets every opposite pair. -/
theorem selector (a b : V) (P : K → Prop) (tree : Cuts K) :
    ∃ f : K → Prop, X.tally a b f ≤ X.bins a b P tree ∧
      ∀ t : K, t ≠ 0 → P (t*t) → f t ∨ f (-t) := by
  induction tree generalizing P with
  | leaf =>
    unfold bins
    by_cases h : X.tally a b (fun t => P (t*t) ∧ 0 < t) ≤ X.tally a b (fun t => P (t*t) ∧ t < 0)
    · refine ⟨fun t => P (t*t) ∧ 0<t,by omega,?_⟩
      intro t ht hp
      have e : -t * -t = t*t := by grind
      grind
    · refine ⟨fun t => P (t*t) ∧ t<0,by omega,?_⟩
      intro t ht hp
      have e : -t * -t = t*t := by grind
      grind
  | fork test l r il ir =>
    obtain ⟨f,lf,hf⟩ := il (fun x => P x ∧ test x)
    obtain ⟨g,lg,hg⟩ := ir (fun x => P x ∧ ¬test x)
    refine ⟨fun t => f t ∨ g t,?_,?_⟩
    · rw [bins]
      have := X.tallyOr a b f g
      omega
    · intro t h p
      by_cases k : test (t*t)
      · have := hf t h ⟨p,k⟩; grind
      · have := hg t h ⟨p,k⟩; grind

theorem bandBound (a b : V) (tree : Cuts K) :
    X.mult a b ≤ X.bins a b (fun _ => True) tree := by
  obtain ⟨f,lf,hf⟩ := X.selector a b (fun _ => True) tree
  apply Int.le_trans _ lf
  apply X.charge
  intro r d
  obtain ⟨c,e,ne,u,v⟩ := (X.two _ _ _).mp d
  obtain ⟨nz,h⟩ := X.pairedCot ne u v
  rcases hf _ nz trivial with w|w
  · exact ⟨c,⟨((X.spec _ _ _ _).mp u).1,w⟩,u⟩
  · exact ⟨e,⟨((X.spec _ _ _ _).mp v).1,by grind
 ⟩,v⟩

omit [IsCharP K 0] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem tallySplit (a b : V) (P f test : K → Prop) :
    X.tally a b (fun t => (P (t*t) ∧ test (t*t)) ∧ f t) +
    X.tally a b (fun t => (P (t*t) ∧ ¬test (t*t)) ∧ f t) =
    X.tally a b (fun t => P (t*t) ∧ f t) := by
  unfold tally
  rw [numTot,numTot,numTot]
  have plus (f g : V → Int) : tot all f + tot all g = tot all (fun i => f i+g i) := (Graph37.plus f g).symm
  rw [plus]
  apply Fan.equalSum
  intro c _
  grind

omit [IsCharP K 0] [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem leafBound (a b : V) (P : K → Prop) (tree : Cuts K) :
    X.bins a b P tree ≤ X.bins a b P .leaf := by
  induction tree generalizing P with
  | leaf => exact Int.le_refl _
  | fork test l r il ir =>
    have u := il (fun x => P x ∧ test x)
    have v := ir (fun x => P x ∧ ¬test x)
    have := X.tallySplit a b P (fun t => 0<t) test
    have := X.tallySplit a b P (fun t => t<0) test
    simp only [bins] at u v ⊢
    omega

omit [IsCharP K 0] [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem deeper (a b : V) (P : K → Prop) (tree u : Cuts K) :
    X.bins a b P (tree.deepen u) ≤ X.bins a b P tree := by
  induction tree generalizing P with
  | leaf => exact X.leafBound a b P u
  | fork test l r il ir =>
    simp only [Cuts.deepen,bins]
    exact Int.add_le_add (il _) (ir _)

def spectrum (trees : V → V → Cuts K) :=
  tot all (fun a => tot all (fun b =>
    if a<b then min 17 (X.bins a b (fun _ => True) (trees a b)) else 0))

theorem spectrumUpper (trees : V → V → Cuts K) :
    X.collisionCount ≤ X.spectrum trees := by
  apply mono
  intro a _
  apply mono
  intro b _
  split
  next h =>
    have l := X.allowed a b (Ne.symm (Fin.ne_of_lt h))
    have := X.bandBound a b (trees a b)
    unfold allowance at l
    omega
  next => omega

omit [IsCharP K 0] [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem refineSpectrum (trees nextCuts : V → V → Cuts K) :
    X.spectrum (fun a b => (trees a b).deepen (nextCuts a b)) ≤ X.spectrum trees := by
  apply mono
  intro a _
  apply mono
  intro b _
  have := X.deeper a b (fun _ => True) (trees a b) (nextCuts a b)
  dsimp only
  split <;> omega

omit [IsCharP K 0] [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem spectrumBudget (trees : V → V → Cuts K) : X.spectrum trees ≤ X.budget := by
  have h := X.refineSpectrum (fun _ _ => .leaf) trees
  simpa only [spectrum,Cuts.deepen,bins,tally,true_and,budget,allowance,posCount,negCount] using h

theorem spectrumRainbow (trees : V → V → Cuts K) (small : X.spectrum trees ≤ 5217) :
    ∃ ys : List V, ys.Nodup ∧ ys.length=5 ∧ ¬X.witness ys :=
  X.rainbowPeak (Int.le_trans (X.spectrumUpper trees) small)

theorem spectrumObstruction (bad : X.Counter) (trees : V → V → Cuts K) :
    5218 ≤ X.spectrum trees ∧
    (X.spectrum trees = 5218 → ∃ r ∈ X.palette, X.repeatedSides r = 666) := by
  have := X.spectrumUpper trees
  have := X.necessaryPeak bad
  exact ⟨by omega,fun _ => (X.universalPeak bad (by omega)).2⟩

#print axioms spectrumUpper
#print axioms refineSpectrum
#print axioms spectrumBudget
#print axioms spectrumRainbow
#print axioms spectrumObstruction
end Config
end
end Sites827
namespace Sites827.Hyper
open Plane827 HullLoss827 Lean.Grind
noncomputable section
open Classical
set_option maxHeartbeats 220000
variable {K : Type} [Field K] [IsCharP K 0]

theorem facts {a b c : Pt K} (ha : a.1*a.2=1) (hb : b.1*b.2=1)
    (hc : c.1*c.2=1) (ab : a.1 ≠ b.1) (ac : a.1 ≠ c.1) (bc : b.1 ≠ c.1) :
    noncol a b c ∧ (b.1-a.1)*cotS a b c = a.1*b.1*c.1+c.2 := by
  have p : area a b c * (a.1*b.1*c.1) = (b.1-a.1)*(c.1-a.1)*(c.1-b.1) := by
    unfold area
    grind
  have z : area a b c ≠ 0 := by grind
  have q : (b.1-a.1)*dotAt a b c = (a.1*b.1*c.1+c.2)*area a b c := by
    unfold dotAt area
    grind
  constructor
  · unfold area at z; unfold noncol; grind
  · unfold cotS; grind

theorem metric {a b c u : Pt K} {r : K} (h : on3 a b c u r)
    (n : noncol a b c) (ab : d a b ≠ 0) :
    4*r = d a b*(1+cotS a b c ^ 2) := by
  rw [cotCenter h n ab]
  have z : 4*r*d a b = d a b ^2 + (2*area a b u)^2 := by
    unfold on3 d at h
    unfold area d
    grind
  grind

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

attribute [local instance] Semiring.natCast
def param (K : Type) [Field K] (i : V) : K :=
  if i.val < 18 then (i.val:K)+2 else -(((i.val-18:Nat):K)+2)
def pt (K : Type) [Field K] (i : V) : Pt K :=
  (param K i,1 / param K i)
omit [IsCharP K 0] in
theorem outside (i : V) : 1 < param K i ^ 2 := by
  have p (n : Nat) : 1 < ((n:K)+2)^2 := by
    have z : 0 ≤ (n:K) := by
      induction n with
      | zero => rw [Semiring.natCast_zero]; grind
      | succ n ih => rw [Semiring.natCast_succ]; grind
    have := OrderedRing.mul_pos (show 0 < (n:K)+1 by grind) (show 0 < (n:K)+3 by grind)
    grind
  unfold param; split
  · exact p _
  · have := p (i.val-18); grind

omit [IsCharP K 0] in
theorem castPos (n : Nat) : 0 ≤ (n:K) := by
  induction n with
  | zero => rw [Semiring.natCast_zero]; grind
  | succ n ih => rw [Semiring.natCast_succ]; grind

omit [IsCharP K 0] in
theorem castLT {m n : Nat} (h : m<n) : (m:K) < (n:K) := by
  have t := castPos (K:=K) (n-m-1)
  have f : (n:K) = (m:K)+((n-m-1:Nat):K)+1 := by
    rw [← Semiring.natCast_add,← Semiring.natCast_succ,show m+(n-m-1)+1=n by omega]
  grind

omit [IsCharP K 0] in
theorem inj {i j : V} (h : param K i = param K j) : i=j := by
  have eq (m n : Nat) (he : (m:K) = (n:K)) : m=n := by
    rcases Nat.lt_trichotomy m n with l|l|l
    · have := castLT (K:=K) l; grind
    · exact l
    · have := castLT (K:=K) l; grind
  have := castPos (K:=K) i.val
  have := castPos (K:=K) j.val
  have := castPos (K:=K) (i.val-18)
  have := castPos (K:=K) (j.val-18)
  unfold param at h
  split at h <;> split at h
  · exact Fin.ext (eq i.val j.val (by grind))
  · grind
  · grind
  · have u := eq (i.val-18) (j.val-18) (by grind)
    revert u; clear h; intro u; apply Fin.ext; omega

omit [IsCharP K 0] in
theorem curve (i : V) : (pt K i).1*(pt K i).2=1 := by
  have := outside (K:=K) i
  simp only [pt]
  have z : param K i ≠ 0 := by intro h; rw [h] at this; grind
  grind

omit [IsCharP K 0] in
theorem dist {a b : V} (h : a ≠ b) : d (pt K a) (pt K b) ≠ 0 := by
  have q : (pt K a).1 ≠ (pt K b).1 := fun e => h (inj e)
  have := OrderedRing.sq_nonneg (a:=(pt K a).2-(pt K b).2)
  have sq (x : K) (ne : x ≠ 0) : 0 < x^2 := by
    by_cases hn : 0 < x
    · have := OrderedRing.mul_pos hn hn; grind
    · have u : 0 < -x := by grind
      have := OrderedRing.mul_pos u u; grind
  have := sq ((pt K a).1-(pt K b).1) (by grind)
  unfold d
  grind

omit [IsCharP K 0] in
theorem prodFar {a b c e : K} (ha : 1 < a^2) (hb : 1 < b^2) (hc : 1 < c^2) (he : 1 < e^2) :
    a*b*c*e ≠ 1 ∧ a*b*c*e ≠ -1 := by
  have ok (x : K) (h : 1 < x^2) : x ≠ 1 ∧ x ≠ -1 := by
    clear ha hb hc he
    constructor <;> intro t <;> rw [t] at h <;> grind
  have m (x y : K) (u : 1 < x^2) (v : 1 < y^2) : 1 < (x*y)^2 := by
    have := OrderedRing.mul_pos (show 0 < x^2-1 by grind) (show 0 < y^2-1 by grind)
    grind
  have := m _ _ (m _ _ (m _ _ ha hb) hc) he
  exact ok _ this

theorem general {a b c : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    noncol (pt K a) (pt K b) (pt K c) ∧
    (param K b-param K a)*cotS (pt K a) (pt K b) (pt K c) =
      param K a*param K b*param K c+(pt K c).2 :=
  facts (curve a) (curve b) (curve c) (fun h => ab (inj h)) (fun h => ac (inj h)) (fun h => bc (inj h))

theorem separate (a b c e : V) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ae : a ≠ e) (be : b ≠ e)
    (eq : cotS (pt K a) (pt K b) (pt K c) = cotS (pt K a) (pt K b) (pt K e)) : c=e := by
  have h := (general (K:=K) ab ac bc).2
  rw [eq,(general ab ae be).2] at h
  have cn : param K c*(pt K c).2=1 := curve c
  have en : param K e*(pt K e).2=1 := curve e
  have ne := (prodFar (outside (K:=K) a) (outside b) (outside c) (outside e)).1
  apply inj (K:=K)
  have z : (param K c-param K e)*(param K a*param K b*param K c*param K e-1)=0 := by grind
  grind

def config (K : Type) [Field K] [IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] : Config K where
  pt := pt K
  inj := fun e => inj (K:=K) (congrArg Prod.fst e)
  sep := fun _ _ h => dist h
  general := fun _ _ _ ab ac bc => (general ab ac bc).1
  four := by
    rintro _ _ _ _ o r ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨c,rfl⟩ ⟨e,rfl⟩ ab ac bc ae be u v
    have ne {i j : V} (h : pt K i ≠ pt K j) : i ≠ j := fun z => h (congrArg (pt K) z)
    apply congrArg (pt K)
    apply separate (K:=K) a b c e (ne ab) (ne ac) (ne bc) (ne ae) (ne be)
    rw [cotCenter u (general (ne ab) (ne ac) (ne bc)).1 (dist (ne ab)),
        cotCenter v (general (ne ab) (ne ae) (ne be)).1 (dist (ne ab))]

theorem mates {a b c e : V} (u : Config.good a b c) (v : Config.good a b e)
    (h : param K c = -param K e) :
    (config K).rad a b c = (config K).rad a b e := by
  have p := (general (K:=K) u.1 u.2.1 u.2.2).2
  have q := (general (K:=K) v.1 v.2.1 v.2.2).2
  have cn : param K c*(pt K c).2=1 := curve c
  have en : param K e*(pt K e).2=1 := curve e
  have bn : param K a ≠ param K b := fun he => u.1 (inj he)
  have f : (pt K c).2 = -(pt K e).2 := by grind
  have z : cotS (pt K a) (pt K b) (pt K c) = -cotS (pt K a) (pt K b) (pt K e) := by
    have : (param K b-param K a)*(cotS (pt K a) (pt K b) (pt K c)+cotS (pt K a) (pt K b) (pt K e))=0 := by grind
    grind
  have m (i : V) (w : Config.good a b i) :
      4*(config K).rad a b i = d (pt K a) (pt K b)*(1+cotS (pt K a) (pt K b) (pt K i)^2) := by
    obtain ⟨_,_,_,_,_,_,o,t⟩ := ((config K).spec a b i _).mpr ⟨w,rfl⟩
    exact metric t (general w.1 w.2.1 w.2.2).1 (dist w.1)
  have i := m c u
  rw [z] at i
  have j := m e v
  clear p q cn en f z h bn
  grind

abbrev PairId := Fin 18
def plus (i : PairId) : V := ⟨i.val, by omega⟩
def minus (i : PairId) : V := ⟨18+i.val, by omega⟩
def eligible (a b : V) := (List.finRange 18).filter (fun i =>
  decide (a ≠ plus i ∧ b ≠ plus i ∧ a ≠ minus i ∧ b ≠ minus i))

omit [IsCharP K 0] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pairedParam (i : PairId) : param K (plus i) = - param K (minus i) := by
  simp only [param,plus,minus,
    if_neg (show ¬18+i.val < 18 by omega),Nat.add_sub_cancel_left]
  grind
theorem disjoint : ∀ i j : PairId, plus i ≠ minus j := by decide +kernel
theorem plusInj : ∀ i j : PairId, plus i = plus j → i=j := by decide +kernel

theorem active (a b : V) (ab : a ≠ b) (i : PairId) (hi : i ∈ eligible a b) :
    (config K).tri a b (plus i) ((config K).rad a b (plus i)) ∧
    (config K).tri a b (minus i) ((config K).rad a b (plus i)) := by
  simp only [eligible,List.mem_filter,decide_eq_true_eq] at hi
  have p : Config.good a b (plus i) := ⟨ab,hi.2.1,hi.2.2.1⟩
  have q : Config.good a b (minus i) := ⟨ab,hi.2.2.2⟩
  exact ⟨((config K).spec _ _ _ _).mpr ⟨p,rfl⟩,
    ((config K).spec _ _ _ _).mpr ⟨q,(mates p q (pairedParam i)).symm⟩⟩

theorem repeated (K : Type) [Field K] [IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] (a b : V) (ab : a ≠ b) :
    ((eligible a b).length:Int) ≤ (config K).mult a b := by
  let X := config K
  let f := fun i => X.rad a b (plus i)
  have n : (eligible a b).Nodup := (List.nodup_finRange _).sublist List.filter_sublist
  have nd : ((eligible a b).map f).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ n
    intro i j hi hj ne eq
    obtain ⟨u,v⟩ := active (K:=K) a b ab i hi
    have w := (active (K:=K) a b ab j hj).1
    change (config K).rad a b (plus i) = (config K).rad a b (plus j) at eq
    rw [← eq] at w
    have z := X.atMostTwo _ _ _ _ _ _ u v w
    exact z.elim (disjoint i i) (fun w => w.elim (fun t => ne (plusInj i j t)) (fun t => disjoint j i t.symm))
  have inc : (eligible a b).map f ⊆ X.palette.filter (testP (fun r => X.degree a r b=2)) := by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    obtain ⟨u,v⟩ := active (K:=K) a b ab i hi
    apply List.mem_filter.mpr
    refine ⟨(X.paletteSpec _ _ _).2,?_⟩
    simp only [testP,decide_eq_true_eq]
    exact (X.two _ _ _).mpr ⟨_,_,disjoint i i,u,v⟩
  have l := nd.length_le_of_subset inc
  rw [List.length_map] at l
  exact Int.ofNat_le.mpr l

set_option maxHeartbeats 6000000 in
theorem totalPairs :
    tot all (fun a => tot all (fun b => if a<b then ((eligible a b).length:Int) else 0)) = 10710 := by
  decide +kernel

theorem antipodal {a b c e : V} {r : K} (ne : c ≠ e)
    (u : (config K).tri a b c r) (v : (config K).tri a b e r) :
    param K c = -param K e := by
  have p := (((config K).spec _ _ _ _).mp u).1
  have q := (((config K).spec _ _ _ _).mp v).1
  have eq : cotS (pt K a) (pt K b) (pt K c) = -cotS (pt K a) (pt K b) (pt K e) :=
    ((config K).pairedCot ne u v).2
  have h := (general (K:=K) p.1 p.2.1 p.2.2).2
  have j := (general (K:=K) q.1 q.2.1 q.2.2).2
  have cn : param K c*(pt K c).2=1 := curve c
  have en : param K e*(pt K e).2=1 := curve e
  have nz := (prodFar (outside (K:=K) a) (outside b) (outside c) (outside e)).2
  clear u v p q
  have z : (param K c+param K e)*(param K a*param K b*param K c*param K e+1)=0 := by grind
  grind

omit [IsCharP K 0] in
theorem posIndex {i : V} (h : 0 < param K i) : ∃ t : PairId, i=plus t := by
  have := castPos (K:=K) (i.val-18)
  unfold param at h
  split at h
  next l => exact ⟨⟨i.val,l⟩,rfl⟩
  next => grind

theorem onlyPairs (K : Type) [Field K] [IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] (a b : V) :
    (config K).mult a b ≤ ((eligible a b).length:Int) := by
  let X := config K
  let ys := X.palette.filter (testP (fun r => X.degree a r b=2))
  have n : ys.Nodup := (X.paletteSpec a b a).1.sublist List.filter_sublist
  have inc : ys ⊆ (eligible a b).map (fun i => X.rad a b (plus i)) := by
    intro r hr
    have d := (List.mem_filter.mp hr).2
    simp only [testP,decide_eq_true_eq] at d
    obtain ⟨c,e,ne,u,v⟩ := (X.two _ _ _).mp d
    have helper (i j : V) (w : X.tri a b i r) (y : X.tri a b j r)
        (eq : param K i = -param K j) (pos : 0 < param K i) :
        r ∈ (eligible a b).map (fun k => X.rad a b (plus k)) := by
      obtain ⟨k,rfl⟩ := posIndex pos
      have jp : j = minus k := by
        apply inj (K:=K)
        have z := pairedParam (K:=K) k
        grind
      subst j
      obtain ⟨g,f⟩ := (X.spec _ _ _ _).mp w
      have l := ((X.spec _ _ _ _).mp y).1
      refine List.mem_map.mpr ⟨k,?_,f⟩
      exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true ⟨g.2.1,g.2.2,l.2⟩⟩
    have t := antipodal ne u v
    by_cases h : 0 < param K c
    · exact helper c e u v t h
    · have nz : param K e ≠ 0 := by
        have m := outside (K:=K) e
        intro z; rw [z] at m; grind
      exact helper e c v u (by grind) (by grind)
  have l := n.length_le_of_subset inc
  rw [List.length_map] at l
  exact Int.ofNat_le.mpr l

theorem exactCount (K : Type) [Field K] [IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] :
    (config K).collisionCount = 10710 := by
  rw [← totalPairs]
  apply Fan.equalSum
  intro a _
  apply Fan.equalSum
  intro b _
  by_cases h : a<b
  · rw [if_pos h,if_pos h]
    exact Int.le_antisymm (onlyPairs K a b) (repeated K a b (Fin.ne_of_lt h))
  · rw [if_neg h,if_neg h]

def five : List V := [0,1,2,3,4]
def triples : List (V × V × V) :=
  five.flatMap (fun a => five.flatMap (fun b =>
    (five.filter (fun c => decide (a ≠ b ∧ a ≠ c ∧ b ≠ c))).map (fun c => (a,b,c))))

def measure (x : V × V × V) : Rat :=
  let a := pt Rat x.1
  let b := pt Rat x.2.1
  let c := pt Rat x.2.2
  d a b*(1+cotS a b c ^ 2)
def compatible (x y : V × V × V) : Bool :=
  let ys := [y.1,y.2.1,y.2.2]
  decide (x.1 ∈ ys ∧ x.2.1 ∈ ys ∧ x.2.2 ∈ ys)

set_option maxHeartbeats 6000000 in
theorem finiteCheck :
    triples.all (fun x => triples.all (fun y =>
      (measure x != measure y) || compatible x y)) = true := by
  decide +kernel

theorem measureAt {a b c : V} {r : Rat} (h : Config.contained five a b c)
    (u : (config Rat).tri a b c r) : (a,b,c) ∈ triples ∧ measure (a,b,c)=4*r := by
  have g := (((config Rat).spec _ _ _ _).mp u).1
  obtain ⟨_,_,_,_,_,_,o,t⟩ := u
  exact ⟨List.mem_flatMap.mpr ⟨a,h.1,List.mem_flatMap.mpr ⟨b,h.2.1,
    List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨h.2.2,decide_eq_true g⟩,rfl⟩⟩⟩,
    (metric t (general g.1 g.2.1 g.2.2).1 (dist g.1)).symm⟩

theorem exampleRainbow :
    five.Nodup ∧ five.length=5 ∧ ¬(config Rat).witness five := by
  refine ⟨by decide, rfl,?_⟩
  rintro ⟨a,b,c,i,j,k,r,h,g,ne,u,v⟩
  obtain ⟨x,p⟩ := measureAt h u
  obtain ⟨y,q⟩ := measureAt g v
  have z := List.all_eq_true.mp (List.all_eq_true.mp finiteCheck _ x) _ y
  simp only [p,q,bne_self_eq_false,Bool.false_or] at z
  exact ne (of_decide_eq_true z)

#print axioms config
#print axioms exactCount
#print axioms exampleRainbow
end
end Sites827.Hyper
namespace Sites827.Rect
open Plane827 HullLoss827 Lean.Grind
noncomputable section
open Classical
set_option maxHeartbeats 600000
variable {K : Type} [Field K]
def f (x : K) := x + 1/x
def F (a b c : K) := f (a*b*c) + f a + f b + f c

theorem flip (a b c : K) : F a b c = F b a c := by
  have h : a*b=b*a := by grind
  unfold F; rw [h]; grind

theorem back (a b c : K) : F a b c = F a c b := by
  have h : a*b*c=a*c*b := by grind
  unfold F; rw [h]; grind

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem grow {a b : K} (ha : 1 ≤ a) (ab : a < b) : f a < f b := by
  have pa : 0 < a := by grind
  have pb : 0 < b := by grind
  have p := OrderedRing.mul_pos pa pb
  have u := OrderedRing.mul_nonneg (show 0 ≤ a-1 by grind) (show 0 ≤ b-1 by grind)
  have w := OrderedRing.mul_pos (show 0 < b-a by grind) (show 0 < a*b-1 by grind)
  have eq : (f b - f a)*(a*b)=(b-a)*(a*b-1) := by
    unfold f; grind
  rw [← eq] at w
  have := OrderedRing.mul_pos_iff.mp w
  grind

theorem up {a b c e : K} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (ce : c < e) :
    F a b c < F a b e := by
  have mul {x y : K} (hx : 1 ≤ x) (hy : 1 ≤ y) : 1 ≤ x*y := by
    have := OrderedRing.mul_nonneg (show 0 ≤ x-1 by grind) (show 0 ≤ y by grind)
    grind
  have m := mul ha hb
  have u := OrderedRing.mul_pos (show 0 < a*b by grind) (show 0 < e-c by grind)
  have v := grow (mul m hc) (show a*b*c < a*b*e by grind)
  have := grow hc ce
  unfold F; grind

theorem upFirst {a b c e : K} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (ae : a < e) :
    F a b c < F e b c := by
  rw [flip a,back b a,flip e,back b e]
  exact up hb hc ha ae

theorem upMid {a b c e : K} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (be : b < e) :
    F a b c < F a e c := by
  rw [back a b,back a e]
  exact up ha hc hb be

theorem spread {a b c d : K} (l : 1 ≤ a) (h : a < b) (i : b < c) (j : c < d)
    (p : a*d=b*c) : f a+f d ≠ f b+f c := by
  have t := OrderedRing.mul_pos (show 0 < b-a by grind) (show 0 < c-a by grind)
  have m := OrderedRing.mul_pos (show 0 < a by grind) (show 0 < d by grind)
  have one (x y : K) (px : 0 < x) (py : 0 < y) : (f x+f y)*(x*y)=(x+y)*(x*y+1) := by
    unfold f; grind
  have u := one a d (by grind) (by grind)
  have v := one b c (by grind) (by grind)
  rw [← p] at v
  intro eq
  rw [eq,v] at u
  have z : (a+d-b-c)*(a*d+1)=0 := by grind
  have nz : a*d+1 ≠ 0 := by grind
  have w : a+d-b-c=0 := by clear u v eq one; grind
  have : (b-a)*(c-a)=0 := by grind
  exact (show (b-a)*(c-a) ≠ 0 by grind) this

theorem crossUnique {x y e g : K} (px : 0 < x) (py : 0 < y) (pe : 0 < e) (pg : 0 < g)
    (xy : x ≠ y) (eq : f (x*e)-f (y*e) = f (x*g)-f (y*g)) : e=g := by
  have pos := OrderedRing.mul_pos (OrderedRing.mul_pos px py) (OrderedRing.mul_pos pe pg)
  have calcF (r s t : K) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
      (f (r*t)-f (s*t))*(r*s*t) = (r-s)*(r*s*t*t-1) := by
    have rt := OrderedRing.mul_pos hr ht
    have st := OrderedRing.mul_pos hs ht
    have er : (1/(r*t))*(r*t)=1 := by grind
    have es : (1/(s*t))*(s*t)=1 := by grind
    unfold f; grind
  have u := calcF x y e px py pe
  have v := calcF x y g px py pg
  rw [eq] at u
  have factor : (x-y)*(e-g)*(x*y*e*g+1)=0 := by grind
  have nz : x*y*e*g+1 ≠ 0 := by grind
  grind

theorem lastTie {a b c d e g : K} (l : 1 ≤ a) (h : a < b) (i : b < c) (j : c < d)
    (pe : d < e) (pg : d < g)
    (u : F a d e = F b c e) (v : F a d g = F b c g) : e=g := by
  unfold F at u v
  by_cases eq : a*d=b*c
  · rw [eq] at u
    exact False.elim (spread l h i j eq (by grind))
  exact crossUnique (OrderedRing.mul_pos (show 0 < a by grind) (show 0 < d by grind))
    (OrderedRing.mul_pos (show 0 < b by grind) (show 0 < c by grind))
    (by grind) (by grind) eq (by grind)

def values (a b c d e : K) :=
  [F a b c,F a b d,F a c d,F b c d,F a b e,F a c e,F a d e,F b c e,F b d e,F c d e]

def safe (a b c d e : K) :=
  F a b e ≠ F a c d ∧ F a b e ≠ F b c d ∧ F a c e ≠ F b c d ∧
  F a d e ≠ F b c d ∧ F a d e ≠ F b c e

theorem distinct {a b c d e : K} (l : 1 ≤ a) (h : a < b) (i : b < c) (j : c < d)
    (k : d < e) (s : safe a b c d e) : (values a b c d e).Nodup := by
  have lb : 1 ≤ b := by grind
  have lc : 1 ≤ c := by grind
  have ld : 1 ≤ d := by grind
  have le : 1 ≤ e := by grind
  have := up l lb lc j
  have := upMid l lb ld i
  have := upFirst l lc ld h
  have := up l lb ld k
  have := upMid l lb le i
  have := upMid l lc le j
  have := upFirst l lc le h
  have := upFirst l ld le h
  have := upMid lb lc le j
  have := upFirst lb ld le i
  have := up l lc ld k
  have := up lb lc ld k
  unfold safe at s
  simp only [values,List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
  grind (splits := 100)

theorem avoid {α : Type} (xs : List α) (nd : xs.Nodup) (p : α → Prop)
    (uniq : ∀ i ∈ xs, ∀ j ∈ xs, p i → p j → i=j) :
    ∃ ys : List α, ys ⊆ xs ∧ ys.Nodup ∧ xs.length ≤ ys.length+1 ∧ ∀ j ∈ ys, ¬p j := by
  by_cases ex : ∃ i ∈ xs, p i
  · obtain ⟨i,hi,hp⟩ := ex
    refine ⟨xs.erase i,fun _ m => List.mem_of_mem_erase m,nd.erase _,?_,?_⟩
    · rw [List.length_erase_of_mem hi]; omega
    · intro j hj pj
      have n := nd.mem_erase_iff.mp hj
      exact n.1 (uniq _ n.2 _ hi pj hp)
  · exact ⟨xs,fun _ m => m,nd,by omega,fun j m p => ex ⟨j,m,p⟩⟩

theorem uniqueHit {a b c d t : K} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 1 ≤ c) (hd : 1 ≤ d) (u : F a b c = t) (v : F a b d = t) : c=d := by
  by_cases k : c < d
  · have := up ha hb hc k; grind
  by_cases j : d < c
  · have := up ha hb hd j; grind
  grind

theorem chooseLast {a b c d : K} (l : 1 ≤ a) (h : a < b) (i : b < c) (j : c < d)
    (xs : List K) (nd : xs.Nodup) (len : 6 ≤ xs.length) (gt : ∀ e ∈ xs, d < e) :
    ∃ e ∈ xs, (values a b c d e).Nodup := by
  have lb : 1 ≤ b := by grind
  have lc : 1 ≤ c := by grind
  have ld : 1 ≤ d := by grind
  have low (e : K) (m : e ∈ xs) : 1 ≤ e := by have := gt e m; grind
  obtain ⟨ys,s,n,r,p⟩ := avoid xs nd (fun e => F a b e = F a c d)
    (fun x mx y my => uniqueHit l lb (low x mx) (low y my))
  obtain ⟨zs,t,o,u,q⟩ := avoid ys n (fun e => F a b e = F b c d)
    (fun x mx y my => uniqueHit l lb (low x (s mx)) (low y (s my)))
  obtain ⟨ws,v,m,w,f1⟩ := avoid zs o (fun e => F a c e = F b c d)
    (fun x mx y my => uniqueHit l lc (low x (s (t mx))) (low y (s (t my))))
  obtain ⟨us,g,nn,rr,f2⟩ := avoid ws m (fun e => F a d e = F b c d)
    (fun x mx y my => uniqueHit l ld (low x (s (t (v mx)))) (low y (s (t (v my)))))
  have sub : us ⊆ xs := fun _ h => s (t (v (g h)))
  obtain ⟨ls,jj,_,sz,f3⟩ := avoid us nn (fun e => F a d e = F b c e)
    (fun x mx y my => lastTie l h i j (gt x (sub mx)) (gt y (sub my)))
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil ls (by intro eq; rw [eq] at sz; simp at sz; omega)
  have eu := jj he
  have ew := g eu
  have ez := v ew
  exact ⟨e,sub eu,distinct l h i j (gt e (sub eu)) ⟨p e (t ez),q e ez,f1 e ew,f2 e eu,f3 e he⟩⟩

theorem half (xs : List V) (nd : xs.Nodup) (p : V → Prop) :
    ∃ ys : List V, ys ⊆ xs ∧ ys.Nodup ∧ xs.length ≤ 2*ys.length ∧
      ((∀ i ∈ ys, p i) ∨ ∀ i ∈ ys, ¬p i) := by
  let f := fun i => decide (p i)
  have := filteredLen xs f
  by_cases h : xs.length ≤ 2*(xs.filter f).length
  · exact ⟨_,fun _ m => (List.mem_filter.mp m).1,nd.filter _,h,.inl (fun _ m => of_decide_eq_true (List.mem_filter.mp m).2)⟩
  · refine ⟨xs.filter (fun i => !f i),fun _ m => (List.mem_filter.mp m).1,nd.filter _,by omega,.inr ?_⟩
    intro i m
    simpa [f] using (List.mem_filter.mp m).2

theorem selectWithin (g : V → K) (xs : List V) (nd : xs.Nodup) (len : 10 ≤ xs.length)
    (lo : ∀ i ∈ xs, 1 ≤ g i) (inj : ∀ i ∈ xs, ∀ j ∈ xs, g i = g j → i=j) :
    ∃ a b c d e : V, [a,b,c,d,e] ⊆ xs ∧ [a,b,c,d,e].Nodup ∧
      (values (g a) (g b) (g c) (g d) (g e)).Nodup := by
  let le := fun i j => decide (g i ≤ g j)
  have perm := List.mergeSort_perm xs le
  have pair := List.pairwise_mergeSort (le:=le) (by intro a b c; simp [le];grind)
    (by intro a b; simp [le];grind) xs
  have sorted : (xs.mergeSort le).Pairwise (fun i j => g i < g j) := by
    apply List.Pairwise.imp_of_mem _ (pair.and (perm.nodup_iff.mpr nd))
    intro a b ha hb hh
    have u : g a ≤ g b := of_decide_eq_true hh.1
    have v := inj a (perm.mem_iff.mp ha) b (perm.mem_iff.mp hb)
    have w := hh.2
    grind
  generalize he : xs.mergeSort le = ys at sorted perm
  have size := perm.length_eq
  match ys with
  | [] | [_] | [_,_] | [_,_,_] => simp at size; omega
  | a::b::c::d::rest =>
    have n := perm.nodup_iff.mpr nd
    simp only [List.pairwise_cons] at sorted
    have m : (rest.map g).Nodup := by
      rw [List.Nodup,List.pairwise_map]
      exact List.Pairwise.imp (fun {i j} (lt : g i < g j) => show g i ≠ g j by grind) sorted.2.2.2.2
    obtain ⟨t,mt,ht⟩ := chooseLast (lo a (perm.mem_iff.mp (by simp)))
      (sorted.1 b (by simp)) (sorted.2.1 c (by simp)) (sorted.2.2.1 d (by simp))
      _ m (by simp at size; rw [List.length_map]; omega)
      (by intro e me; obtain ⟨i,mi,rfl⟩ := List.mem_map.mp me; exact sorted.2.2.2.1 i mi)
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp mt
    refine ⟨a,b,c,d,e,?_,?_,ht⟩
    · intro i m
      apply perm.mem_iff.mp
      simp at m ⊢
      grind
    simp at n ⊢
    grind

theorem select (g : V → K) (xs : List V) (nd : xs.Nodup) (len : 10 ≤ xs.length)
    (lo : ∀ i ∈ xs, 1 ≤ g i) (inj : ∀ i ∈ xs, ∀ j ∈ xs, g i = g j → i=j) :
    ∃ a b c d e : V, [a,b,c,d,e].Nodup ∧
      (values (g a) (g b) (g c) (g d) (g e)).Nodup := by
  obtain ⟨a,b,c,d,e,_,n,h⟩ := selectWithin g xs nd len lo inj
  exact ⟨a,b,c,d,e,n,h⟩

abbrev Triple := V × V × V
def triples (a b c d e : V) : List Triple :=
  [(a,b,c),(a,b,d),(a,c,d),(b,c,d),(a,b,e),(a,c,e),(a,d,e),(b,c,e),(b,d,e),(c,d,e)]
def covers (t : Triple) (i j k : V) :=
  Config.contained [t.1,t.2.1,t.2.2] i j k

set_option maxHeartbeats 3000000 in
theorem classify {a b c d e i j k : V} (h : Config.contained [a,b,c,d,e] i j k) :
    ∃ t ∈ triples a b c d e, covers t i j k := by
  simp [Config.contained,triples,covers] at *
  grind (splits := 200)

def score (g : V → K) (t : Triple) := F (g t.1) (g t.2.1) (g t.2.2)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem covered (g : V → K) {t : Triple} {i j k : V} (h : covers t i j k)
    (u : Config.good i j k) :
    score g t = F (g i) (g j) (g k) ∧ ∀ x : V, x ∈ [t.1,t.2.1,t.2.2] → x ∈ [i,j,k] := by
  obtain ⟨a,b,c⟩ := t
  have := flip (g a) (g b) (g c)
  have := back (g a) (g b) (g c)
  have := back (g b) (g a) (g c)
  have := flip (g a) (g c) (g b)
  have := flip (g b) (g c) (g a)
  simp [score,covers,Config.contained,Config.good] at *
  grind

theorem mapUniq {α β : Type} (f : α → β) (xs : List α) (h : (xs.map f).Nodup)
    {x y : α} (mx : x ∈ xs) (my : y ∈ xs) (eq : f x = f y) : x=y := by
  induction xs with
  | nil => simp at mx
  | cons a xs ih =>
    simp only [List.map_cons,List.nodup_cons,List.mem_cons] at h mx my
    rcases mx with rfl|m <;> rcases my with rfl|n
    · rfl
    · exact False.elim (h.1 (List.mem_map.mpr ⟨_,n,eq.symm⟩))
    · exact False.elim (h.1 (List.mem_map.mpr ⟨_,m,eq⟩))
    · exact ih h.2 m n

variable [IsCharP K 0]
def Similar (T : Pt K → Pt K) (s : K) := s ≠ 0 ∧ ∀ a b, d (T a) (T b) = s*d a b
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [IsCharP K 0] in
theorem formula (a b c u v w q : K) (p : a*u=1) (r : b*v=1) (h : c*w=1)
    (cot : (b-a)*q=a*b*c+w) :
    ((a-b)^2+(u-v)^2)*(1+q^2) = F (a^2) (b^2) (c^2) := by
  have inv (x y : K) (xy : x*y=1) : f (x^2) = x^2+y^2 := by unfold f; grind
  have g : a^2*b^2*c^2=(a*b*c)^2 := by grind
  unfold F
  rw [g, inv a u p, inv b v r, inv c w h, inv (a*b*c) (u*v*w) (by grind)]
  have l : u-v=(b-a)*(u*v) := by grind
  have m : (b-a)^2+(a*b*c+w)^2 = a^2+b^2+(a*b*c)^2+w^2 := by grind
  calc
    _ = (1+(u*v)^2)*((b-a)^2+((b-a)*q)^2) := by rw [l]; grind
    _ = (1+(u*v)^2)*(a^2+b^2+(a*b*c)^2+w^2) := by rw [cot,m]
    _ = _ := by grind

section
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable (X : Config K) {T : Pt K → Pt K} {s : K}

omit [IsCharP K 0] in
theorem mapCircle (sim : Similar T s) {a b c o : Pt K} {r : K} (h : on3 a b c o r) :
    on3 (T a) (T b) (T c) (T o) (s*r) := by
  simp only [on3,sim.2,h.1,h.2.1,h.2.2,and_self]

omit [IsCharP K 0] in
theorem separate (sim : Similar T s) {i j : V} (ne : i ≠ j) :
    d (T (X.pt i)) (T (X.pt j)) ≠ 0 := by
  rw [sim.2]; have := sim.1; have := X.sep i j ne; grind

omit [IsCharP K 0] in
theorem firstWithin (sim : Similar T s) {xs : List V} (curve : ∀ i ∈ xs, (T (X.pt i)).1*(T (X.pt i)).2=1)
    {i j : V} (mi : i ∈ xs) (mj : j ∈ xs) (ne : i ≠ j) : (T (X.pt i)).1 ≠ (T (X.pt j)).1 := by
  have := separate X sim ne
  have := curve i mi
  have := curve j mj
  unfold d at *
  grind

omit [IsCharP K 0] in
theorem first (sim : Similar T s) (curve : ∀ i, (T (X.pt i)).1*(T (X.pt i)).2=1)
    {i j : V} (ne : i ≠ j) : (T (X.pt i)).1 ≠ (T (X.pt j)).1 := by
  exact firstWithin X sim (xs:=all) (fun i _ => curve i) (List.mem_finRange _) (List.mem_finRange _) ne

theorem measuredWithin (sim : Similar T s) {xs : List V} (curve : ∀ i ∈ xs, (T (X.pt i)).1*(T (X.pt i)).2=1)
    {i j k : V} {r : K} (m : Config.contained xs i j k) (tri : X.tri i j k r) :
    4*(s*r) = F ((T (X.pt i)).1^2) ((T (X.pt j)).1^2) ((T (X.pt k)).1^2) := by
  obtain ⟨ab,ac,bc⟩ := ((X.spec _ _ _ _).mp tri).1
  obtain ⟨_,_,_,_,_,_,o,ho⟩ := tri
  have u := Hyper.facts (a:=T (X.pt i)) (b:=T (X.pt j)) (c:=T (X.pt k))
    (curve i m.1) (curve j m.2.1) (curve k m.2.2) (firstWithin X sim curve m.1 m.2.1 ab)
    (firstWithin X sim curve m.1 m.2.2 ac) (firstWithin X sim curve m.2.1 m.2.2 bc)
  rw [Hyper.metric (mapCircle sim ho) u.1 (separate X sim ab)]
  exact formula _ _ _ _ _ _ _ (curve i m.1) (curve j m.2.1) (curve k m.2.2) u.2

theorem measured (sim : Similar T s) (curve : ∀ i, (T (X.pt i)).1*(T (X.pt i)).2=1)
    {i j k : V} {r : K} (tri : X.tri i j k r) :
    4*(s*r) = F ((T (X.pt i)).1^2) ((T (X.pt j)).1^2) ((T (X.pt k)).1^2) := by
  exact measuredWithin X sim (xs:=all) (fun i _ => curve i) ⟨List.mem_finRange _,List.mem_finRange _,List.mem_finRange _⟩ tri

theorem rainbowWithin (sim : Similar T s) {a b c d e : V} (curve : ∀ i ∈ [a,b,c,d,e], (T (X.pt i)).1*(T (X.pt i)).2=1)
    (h : (values ((T (X.pt a)).1^2) ((T (X.pt b)).1^2)
      ((T (X.pt c)).1^2) ((T (X.pt d)).1^2) ((T (X.pt e)).1^2)).Nodup) :
    ¬X.witness [a,b,c,d,e] := by
  rintro ⟨i,j,k,l,m,n,r,p,q,ne,u,v⟩
  let g := fun i => (T (X.pt i)).1^2
  obtain ⟨x,mx,hx⟩ := classify p
  obtain ⟨y,my,hy⟩ := classify q
  have fx := covered g hx ((X.spec _ _ _ _).mp u).1
  have fy := covered g hy ((X.spec _ _ _ _).mp v).1
  have eq : score g x = score g y :=
    fx.1.trans ((measuredWithin X sim curve p u).symm.trans ((measuredWithin X sim curve q v).trans fy.1.symm))
  have same := mapUniq (score g) (triples a b c d e) h mx my eq
  subst y
  exact ne ⟨fy.2 i hx.1,fy.2 j hx.2.1,fy.2 k hx.2.2⟩
theorem rainbow (sim : Similar T s) (curve : ∀ i, (T (X.pt i)).1*(T (X.pt i)).2=1)
    {a b c d e : V} (h : (values ((T (X.pt a)).1^2) ((T (X.pt b)).1^2)
      ((T (X.pt c)).1^2) ((T (X.pt d)).1^2) ((T (X.pt e)).1^2)).Nodup) :
    ¬X.witness [a,b,c,d,e] := by
  exact rainbowWithin X sim (fun i _ => curve i) h

end

omit [IsCharP K 0] in
theorem dual (x y : K) (h : x*y=1) (l : ¬1 ≤ x^2) : 1 ≤ y^2 := by
  have p := OrderedRing.mul_pos (show 0<1-x^2 by grind)
    (show 0<y^2 by
      have ny : y ≠ 0 := by grind
      have := OrderedRing.mul_pos_iff.mpr (show 0<y ∧ 0<y ∨ y<0 ∧ y<0 by grind)
      grind)
  have eq : (1-x^2)*y^2=y^2-1 := by grind
  rw [eq] at p
  grind

omit [IsCharP K 0] in
theorem sameSq {x y : K} (h : (0 ≤ x ∧ 0 ≤ y) ∨ (¬0 ≤ x ∧ ¬0 ≤ y))
    (e : x^2=y^2) : x=y := by
  have z : (x-y)*(x+y)=0 := by grind
  have orr : x=y ∨ x+y=0 := by grind
  grind

theorem rainbowRect (X : Config K) (T : Pt K → Pt K) (s : K) (sim : Similar T s)
    (curve : ∀ i, (T (X.pt i)).1*(T (X.pt i)).2=1) :
    ∃ ys : List V, ys.Nodup ∧ ys.length=5 ∧ ¬ X.witness ys := by
  let x := fun i => (T (X.pt i)).1
  let y := fun i => (T (X.pt i)).2
  obtain ⟨xs,_,nx,lx,sg⟩ := half all (List.nodup_finRange _) (fun i => 0 ≤ x i)
  obtain ⟨ys,sub,ny,ly,side⟩ := half xs nx (fun i => 1 ≤ x i ^ 2)
  have size : 10 ≤ ys.length := by simp [all] at lx; omega
  have inj (i : V) (m : i ∈ ys) (j : V) (n : j ∈ ys) (u : x i ^ 2 = x j ^ 2) : i=j := by
    have eq := sameSq (sg.imp (fun p => ⟨p i (sub m),p j (sub n)⟩)
      (fun p => ⟨p i (sub m),p j (sub n)⟩)) u
    by_cases h : i=j
    · exact h
    · exact False.elim (first X sim curve h eq)
  rcases side with lo|hi
  · obtain ⟨a,b,c,d,e,nd,h⟩ := select (fun i => x i ^ 2) ys ny size lo inj
    exact ⟨_,nd,rfl,rainbow X sim curve h⟩
  · have inv (i : V) : x i * y i = 1 := curve i
    have iy (i : V) (m : i ∈ ys) (j : V) (n : j ∈ ys) (u : y i ^ 2 = y j ^ 2) : i=j := by
      apply inj i m j n
      have := inv i; have := inv j; grind
    obtain ⟨a,b,c,d,e,nd,h⟩ := select (fun i => y i ^ 2) ys ny size
      (fun i m => dual _ _ (inv i) (hi i m)) iy
    let U := fun p => ((T p).2,(T p).1)
    have su : Similar U s := by
      refine ⟨sim.1,fun p q => ?_⟩
      rw [← sim.2]; simp only [U,Plane827.d]; grind
    exact ⟨_,nd,rfl,rainbow X su (by intro i; simp only [U]; have := curve i; grind) h⟩

#print axioms rainbowRect
end
end Sites827.Rect
namespace Sites827.Rect
open Plane827 HullLoss827 Lean.Grind
noncomputable section
open Classical
set_option maxHeartbeats 1300000
variable {K : Type} [Field K]

def frame (u v : K) (b p : Pt K) : Pt K :=
  (u*(p.1-b.1)+v*(p.2-b.2)-1,u*(p.2-b.2)-v*(p.1-b.1))

theorem frameSim (u v : K) (b : Pt K) (h : u^2+v^2 ≠ 0) :
    Similar (frame u v b) (u^2+v^2) := by
  refine ⟨h,fun p q => ?_⟩
  simp only [frame,d]; grind

theorem frameGen (u v : K) (b : Pt K) (h : u^2+v^2 ≠ 0)
    {p q r : Pt K} (n : noncol p q r) :
    noncol (frame u v b p) (frame u v b q) (frame u v b r) := by
  have eq : area (frame u v b p) (frame u v b q) (frame u v b r) =
      (u^2+v^2)*area p q r := by simp only [frame,area]; grind
  unfold area at eq
  unfold noncol at *
  grind

variable [IsCharP K 0]
theorem normalizeExplicit (a b : Pt K) (n : d a b ≠ 0) :
    ∃ T : Pt K → Pt K, ∃ s, Similar T s ∧ T a=(1,0) ∧ T b=(-1,0) ∧
      (∀ p q r, noncol p q r → noncol (T p) (T q) (T r)) ∧ ∃ u v, T = frame u v b ∧ u^2+v^2 ≠ 0 := by
  let z := 2/d a b
  let u := z*(a.1-b.1)
  let v := z*(a.2-b.2)
  have hz : z*d a b=2 := by unfold z; grind
  have eq : u^2+v^2=z^2*d a b := by unfold u v d; grind
  have nz : u^2+v^2 ≠ 0 := by rw [eq]; grind
  refine ⟨_,_,frameSim u v b nz,?_,?_,(fun _ _ _ => frameGen u v b nz),u,v,rfl,nz⟩
  · apply Prod.ext <;> simp only [frame,u,v] <;> unfold d at hz <;> grind
  · apply Prod.ext <;> simp only [frame] <;> grind

theorem normalize (a b : Pt K) (n : d a b ≠ 0) :
    ∃ T : Pt K → Pt K, ∃ s, Similar T s ∧ T a=(1,0) ∧ T b=(-1,0) ∧
      ∀ p q r, noncol p q r → noncol (T p) (T q) (T r) := by
  obtain ⟨T,s,h,l,r,g,_⟩ := normalizeExplicit a b n
  exact ⟨T,s,h,l,r,g⟩
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def locus (L : K) (p : Pt K) := p.1*p.1-p.2*p.2-1 = L*(p.1*p.2)
def Rotate (t w : K) (p : Pt K) : Pt K := ((p.1+t*p.2)*w,(t*p.1-p.2)*w)

theorem toRectExplicit (L : K) (root : ∀ z : K, 0 < z → ∃ w, w*w=z) :
    ∃ U : Pt K → Pt K, ∃ s, Similar U s ∧ (∀ p, locus L p → (U p).1*(U p).2=1) ∧ ∃ t w, U = Rotate t w ∧ s=(1+t*t)*w^2 := by
  obtain ⟨a,ha⟩ := chartExists L root
  have ex : ∃ t, 0 < t ∧ t*(t+L)=1 := by
    by_cases h : 0 < a
    · exact ⟨a,h,ha⟩
    have m := OrderedRing.mul_pos_iff.mp (show 0<a*(a+L) by rw [ha]; grind)
    exact ⟨-(a+L),by grind,by grind⟩
  obtain ⟨t,ht,eq⟩ := ex
  obtain ⟨v,hv⟩ := root t ht
  have vn : v ≠ 0 := by intro e; rw [e] at hv; grind
  let w := 1/v
  have vw : v*w=1 := by unfold w; grind
  have tw : t*w^2=1 := by grind
  refine ⟨Rotate t w,(1+t*t)*w^2,⟨?_,?_⟩,?_,t,w,rfl,rfl⟩
  · have := OrderedRing.mul_pos ht ht
    have n : 1+t*t ≠ 0 := by grind
    grind
  · intro p q; simp only [Rotate,d]; grind
  · intro p hp
    have m : (p.1+t*p.2)*(t*p.1-p.2)=t := by unfold locus at hp; grind
    simp only [Rotate]; grind
theorem toRect (L : K) (root : ∀ z : K, 0 < z → ∃ w, w*w=z) :
    ∃ U : Pt K → Pt K, ∃ s, Similar U s ∧ ∀ p, locus L p → (U p).1*(U p).2=1 := by
  obtain ⟨U,s,h,g,_⟩ := toRectExplicit L root
  exact ⟨U,s,h,g⟩

theorem rainbowLocus (X : Config K) (root : ∀ z : K, 0 < z → ∃ w, w*w=z)
    {T : Pt K → Pt K} {s L : K} (sim : Similar T s) (h : ∀ i, locus L (T (X.pt i))) :
    ∃ ys : List V, ys.Nodup ∧ ys.length=5 ∧ ¬ X.witness ys := by
  obtain ⟨U,r,su,hu,_⟩ := toRectExplicit L root
  apply rainbowRect X (fun p => U (T p)) (r*s) _ (fun i => hu _ (h i))
  refine ⟨?_,fun p q => ?_⟩
  · have := su.1; have := sim.1; grind
  · rw [su.2,sim.2]; grind

def others (c e : V) := (ns c).erase e
theorem otherMem {a c e : V} : a ∈ others c e ↔ a ≠ e ∧ a ≠ c := by
  rw [others,(nd c).mem_erase_iff,mem]
theorem otherLen {c e : V} (ne : c ≠ e) : (others c e).length=35 := by
  rw [others,List.length_erase_of_mem ((mem c e).mpr (Ne.symm ne)),len]

def link (X : Config K) (c e a b : V) := ∃ r, X.tri a b c r ∧ X.tri a b e r

theorem linkEq (X : Config K) {c e a b : V} (ne : c ≠ e)
    {T : Pt K → Pt K} {s : K} (sim : Similar T s)
    (tc : T (X.pt c)=(1,0)) (te : T (X.pt e)=(-1,0)) (h : link X c e a b) :
    let p := T (X.pt a)
    let q := T (X.pt b)
    q.1*q.2*(p.1*p.1-p.2*p.2-1)=p.1*p.2*(q.1*q.1-q.2*q.2-1) := by
  obtain ⟨r,h1,h2⟩ := h
  have ab := ((X.spec _ _ _ _).mp h1).1.1
  obtain ⟨ma,mb,mc,i,j,k,u,hu⟩ := h1
  obtain ⟨_,_,me,_,l,m,v,hv⟩ := h2
  have uv : u ≠ v := by
    intro eq; subst v
    exact ne (X.inj (X.four ma mb mc me i j k l m hu hv))
  have tu : T u ≠ T v := by
    intro eq
    have z := sim.2 u v
    rw [eq] at z
    have zero : d (T v) (T v)=0 := by unfold d; grind
    have nz : d u v ≠ 0 := by have := distPositive u v uv; grind
    have := sim.1; grind
  have x := mapCircle sim hu
  have y := mapCircle sim hv
  rw [tc] at x
  rw [te] at y
  exact conic _ _ _ _ _ _ _ x y (chord (separate X sim ab) tu x.1 x.2.1 y.1 y.2.1)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem offAxis (p : V → Pt K) (gen : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    noncol (p i) (p j) (p k)) (xs : List V) (n : xs.Nodup) (l : xs.length=35) :
    ∃ i ∈ xs, (p i).1 ≠ 0 := by
  match xs with
  | [] | [_] | [_,_] => simp at l
  | a::b::c::rest =>
    simp at n
    have m := gen a b c n.1.1 n.1.2.1 n.2.1.1
    unfold noncol at m
    by_cases h : (p a).1=0
    · by_cases j : (p b).1=0
      · exact ⟨c,by simp,by grind⟩
      · exact ⟨b,by simp,j⟩
    · exact ⟨a,by simp,h⟩

omit [IsCharP K 0] in
theorem locusNZ {L : K} {p : Pt K} (y : p.2 ≠ 0) (h : locus L p) :
    p.1*p.2 ≠ 0 := by
  unfold locus at h
  have := OrderedRing.mul_pos_iff.mpr (show 0<p.2 ∧ 0<p.2 ∨ p.2<0 ∧ p.2<0 by grind)
  intro z
  have x : p.1=0 := by grind
  rw [z,x] at h; grind

omit [IsCharP K 0] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem transfer {L : K} {p q : Pt K} (n : p.1*p.2 ≠ 0) (h : locus L p)
    (eq : q.1*q.2*(p.1*p.1-p.2*p.2-1)=p.1*p.2*(q.1*q.1-q.2*q.2-1)) : locus L q := by
  unfold locus at *; grind

def Cut (R : V → V → Prop) (xs : List V) :=
  ∃ P : V → Prop, (∃ i ∈ xs, P i) ∧ (∃ j ∈ xs, ¬ P j) ∧
    ∀ a ∈ xs, ∀ b ∈ xs, R a b → (P a ↔ P b)

theorem dichotomy (X : Config K) (root : ∀ z : K, 0 < z → ∃ w, w*w=z)
    (c e : V) (ne : c ≠ e) :
    (∃ ys : List V, ys.Nodup ∧ ys.length=5 ∧ ¬ X.witness ys) ∨
    Cut (link X c e) (others c e) := by
  obtain ⟨T,s,sim,tc,te,gen,_⟩ := normalizeExplicit _ _ (X.sep c e ne)
  let p := fun i => T (X.pt i)
  have g (i j k : V) (a : i ≠ j) (b : i ≠ k) (d : j ≠ k) :=
    gen _ _ _ (X.general i j k a b d)
  have y (i : V) (m : i ∈ others c e) : (p i).2 ≠ 0 := by
    obtain ⟨u,v⟩ := otherMem.mp m
    have n := g c e i ne (Ne.symm v) (Ne.symm u)
    rw [tc,te] at n
    simp only [noncol] at n
    unfold p; grind
  obtain ⟨i,mi,xi⟩ := offAxis p g _ ((nd c).erase e) (otherLen ne)
  let L := ((p i).1*(p i).1-(p i).2*(p i).2-1)/((p i).1*(p i).2)
  have hit : locus L (p i) := by have := y i mi; unfold locus L; grind
  by_cases full : ∀ j, locus L (p j)
  · exact .inl (rainbowLocus X root sim full)
  apply Or.inr
  refine ⟨fun j => locus L (p j),⟨i,mi,hit⟩,?_,?_⟩
  · obtain ⟨j,hj⟩ := Classical.not_forall.mp full
    refine ⟨j,otherMem.mpr ⟨?_,?_⟩,hj⟩
    · intro he; subst j; apply hj; simp only [p,te,locus]; grind
    · intro he; subst j; apply hj; simp only [p,tc,locus]; grind
  · intro a ma b mb r
    have eq := linkEq X ne sim tc te r
    exact ⟨fun h => transfer (locusNZ (y a ma) h) h eq,
      fun h => transfer (locusNZ (y b mb) h) h eq.symm⟩
#print axioms dichotomy

/-- Count each unordered side once, in the order induced by the list. -/
def sides (R : V → V → Prop) : List V → Nat
  | [] => 0
  | a::xs => (xs.filter (fun b => decide (R a b))).length + sides R xs

def size (P : V → Prop) (xs : List V) := (xs.filter (fun i => decide (P i))).length
theorem sizes (P : V → Prop) (xs : List V) :
    size P xs + size (fun i => ¬ P i) xs = xs.length := by
  simpa [size] using filteredLen xs (fun i => decide (P i))

theorem sizePos {P : V → Prop} {xs : List V} (h : ∃ i ∈ xs, P i) :
    0 < size P xs := by
  obtain ⟨i,m,p⟩ := h
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨m,decide_eq_true p⟩)

theorem subSize {P Q : V → Prop} {xs : List V} (h : ∀ i ∈ xs, P i → Q i) :
    size P xs ≤ size Q xs := by
  induction xs with
  | nil => simp [size]
  | cons a xs ih =>
    have u := ih (fun i m => h i (by simp [m]))
    have v := h a (by simp)
    unfold size at *
    by_cases p : P a
    · simp [p,v p]; omega
    · by_cases q : Q a <;> simp [p,q] <;> omega

theorem sideBound (R : V → V → Prop) (P : V → Prop) (xs : List V)
    (h : ∀ a ∈ xs, ∀ b ∈ xs, R a b → (P a ↔ P b)) :
    2*sides R xs + 2*size P xs*size (fun i => ¬ P i) xs + xs.length ≤ xs.length*xs.length := by
  induction xs with
  | nil => simp [size,sides]
  | cons a xs ih =>
    have u := ih (fun i m j n => h i (by simp [m]) j (by simp [n]))
    have v (b : V) (m : b ∈ xs) := h a (by simp) b (by simp [m])
    have w := sizes P xs
    rw [sides,List.length_cons,Nat.mul_add (xs.length+1),Nat.add_mul,Nat.mul_one,Nat.one_mul]
    change 2*(size (R a) xs + _) + _ + _ ≤ _
    by_cases p : P a
    · have l : size (R a) xs ≤ size P xs := subSize (fun i m r => (v i m r).mp p)
      have s : size P (a::xs) = size P xs + 1 := by simp [size,p]
      have t : size (fun i => ¬ P i) (a::xs) = size (fun i => ¬ P i) xs := by simp [size,p]
      rw [s,t,Nat.mul_add 2 (size P xs),Nat.add_mul]
      omega
    · have l : size (R a) xs ≤ size (fun i => ¬ P i) xs :=
        subSize (fun i m r q => p ((v i m r).mpr q))
      have s : size P (a::xs) = size P xs := by simp [size,p]
      have t : size (fun i => ¬ P i) (a::xs) = size (fun i => ¬ P i) xs + 1 := by simp [size,p]
      rw [s,t,Nat.mul_add (2*size P xs)]
      omega

theorem cutBound {R : V → V → Prop} {xs : List V} (h : Cut R xs) (l : xs.length=35) :
    sides R xs ≤ 561 ∧ (529 < sides R xs →
      ∃ P : V → Prop, (size P xs=1 ∨ size (fun i => ¬ P i) xs=1) ∧
        ∀ a ∈ xs, ∀ b ∈ xs, R a b → (P a ↔ P b)) := by
  obtain ⟨P,hp,hq,cl⟩ := h
  have b := sideBound R P xs cl
  have s := sizes P xs
  have p := sizePos hp
  have q := sizePos (P:=fun i => ¬ P i) hq
  rw [l] at b s
  rw [Nat.mul_assoc] at b
  have prod (i j : Nat) (n : i+j=35) (u : 0<i) (v : 0<j) :
      34 ≤ i*j ∧ (i*j < 66 → i=1 ∨ j=1) := by
    by_cases a : i=1
    · subst i; rw [Nat.one_mul]; omega
    by_cases c : j=1
    · subst j; rw [Nat.mul_one]; omega
    have low : 66 ≤ i*j := by
      have eq : (i-2)*(j-2)+2*(i+j) = i*j+4 := by
        have ei : i-2+2=i := by omega
        have ej : j-2+2=j := by omega
        have e : (i-2+2)*(j-2+2)=(i-2)*(j-2)+2*(i-2+2+(j-2+2))-4 := by
          simp only [Nat.add_mul,Nat.mul_add,Nat.mul_two]; omega
        rw [ei,ej] at e; omega
      omega
    omega
  have m := prod _ _ s p q
  exact ⟨by omega,fun big => ⟨P,m.2 (by omega),cl⟩⟩

theorem cap (X : Config K) (root : ∀ z : K, 0 < z → ∃ w, w*w=z)
    (bad : X.Counter) (c e : V) (ne : c ≠ e) :
    sides (link X c e) (others c e) ≤ 561 := by
  rcases dichotomy X root c e ne with ⟨ys,n,l,h⟩|cut
  · exact False.elim (h (bad ys n l))
  · exact (cutBound cut (otherLen ne)).1
#print axioms cap

/-- The gap after 529 is structural. A split with at least two vertices
on each side permits only 528 + 1 sides. -/
theorem isolatedOfOne (P : V → Prop) (xs : List V) (one : size P xs=1) :
    ∃ i ∈ xs, P i ∧ ∀ j ∈ xs, P j → j=i := by
  obtain ⟨i,h⟩ := List.length_eq_one_iff.mp one
  have m (j : V) : j ∈ xs ∧ P j ↔ j=i := by
    have e := List.mem_filter (as:=xs) (p:=fun k => decide (P k)) (x:=j)
    rw [h] at e
    simpa using e.symm
  exact ⟨i,((m i).mpr rfl).1,((m i).mpr rfl).2,fun j n a => (m j).mp ⟨n,a⟩⟩

theorem heavy (X : Config K) (root : ∀ z : K, 0 < z → ∃ w, w*w=z)
    (bad : X.Counter) (c e : V) (ne : c ≠ e)
    (big : 529 < sides (link X c e) (others c e)) :
    ∃ i ∈ others c e, ∀ j ∈ others c e, j ≠ i →
      ¬ link X c e i j ∧ ¬ link X c e j i := by
  rcases dichotomy X root c e ne with ⟨ys,n,l,h⟩|cut
  · exact False.elim (h (bad ys n l))
  obtain ⟨P,one,cl⟩ := (cutBound cut (otherLen ne)).2 big
  rcases one with a|b
  · obtain ⟨i,m,p,u⟩ := isolatedOfOne P _ a
    exact ⟨i,m,fun j n v => ⟨fun r => v (u j n ((cl i m j n r).mp p)),
      fun r => v (u j n ((cl j n i m r).mpr p))⟩⟩
  · obtain ⟨i,m,p,u⟩ := isolatedOfOne (fun i => ¬ P i) _ b
    exact ⟨i,m,fun j n v => ⟨fun r => v (u j n (fun q => p ((cl i m j n r).mpr q))),
      fun r => v (u j n (fun q => p ((cl j n i m r).mp q)))⟩⟩
#print axioms heavy
end
end Sites827.Rect
namespace Sites827.Rect
open Plane827 HullLoss827 Lean.Grind
noncomputable section
open Classical
set_option maxHeartbeats 900000
variable {K : Type} [Field K]

/-- An affine similarity reversing orientation, used to represent xy=1. -/
structure Chart (K : Type) [Field K] where
  u : K
  v : K
  x : K
  y : K
  nz : u^2+v^2 ≠ 0

namespace Chart
variable (A B : Chart K)
def X (p : Pt K) := A.u*p.1+A.v*p.2+A.x
def Y (p : Pt K) := A.v*p.1-A.u*p.2+A.y
def On (p : Pt K) := A.X p * A.Y p = 1
def Opp (p q : Pt K) := A.X p+A.X q=0 ∧ A.Y p+A.Y q=0

theorem unique {p q : Pt K} (x : A.X p=A.X q) (y : A.Y p=A.Y q) : p=q := by
  have n := A.nz
  unfold X at x; unfold Y at y
  have h : (A.u^2+A.v^2)*(p.1-q.1)=0 := by grind
  have j : (A.u^2+A.v^2)*(p.2-q.2)=0 := by grind
  apply Prod.ext <;> grind

theorem inject {p q : Pt K} (hp : A.On p) (hq : A.On q) (e : A.X p=A.X q) : p=q := by
  unfold On at hp hq
  exact A.unique e (by grind)

theorem changeCoords :
    ∃ a b c d : K, a^2+b^2 ≠ 0 ∧ ∀ p : Pt K,
      B.X p=a*A.X p+b*A.Y p+c ∧ B.Y p=(-b)*A.X p+a*A.Y p+d := by
  let z := A.u^2+A.v^2
  let a := (B.u*A.u+B.v*A.v)/z
  let b := (B.u*A.v-B.v*A.u)/z
  have nz : z ≠ 0 := A.nz
  have m : a*z=B.u*A.u+B.v*A.v := by unfold a; grind
  have n : b*z=B.u*A.v-B.v*A.u := by unfold b; grind
  have x : a*A.u+b*A.v=B.u := by unfold z at *; grind
  have y : a*A.v-b*A.u=B.v := by unfold z at *; grind
  refine ⟨a,b,B.x-a*A.x-b*A.y,B.y+b*A.x-a*A.y,?_,?_⟩
  · have eq : (a^2+b^2)*z=B.u^2+B.v^2 := by rw [← x,← y]; unfold z; grind
    have := B.nz; grind
  · intro p; unfold X Y; rw [← x,← y]; grind

def poly (a b c d e x : K) := (((a*x+b)*x+c)*x+d)*x+e

theorem fiveRoots {a b c d e i j k l m : K} (nd : [i,j,k,l,m].Nodup)
    (hi : poly a b c d e i=0) (hj : poly a b c d e j=0)
    (hk : poly a b c d e k=0) (hl : poly a b c d e l=0) (hm : poly a b c d e m=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 := by
  simp at nd
  have sub (x : K) (n : x ≠ i) (h : poly a b c d e x=0) :
      ((a*x+(a*i+b))*x+((a*i+b)*i+c))*x+(((a*i+b)*i+c)*i+d)=0 := by
    unfold poly at hi h; grind
  have cubic (A B C D : K) (h : ((A*j+B)*j+C)*j+D=0)
      (u : ((A*k+B)*k+C)*k+D=0) (v : ((A*l+B)*l+C)*l+D=0)
      (w : ((A*m+B)*m+C)*m+D=0) : A=0 ∧ B=0 ∧ C=0 ∧ D=0 := by
    have diff (x : K) (n : x ≠ j) (q : ((A*x+B)*x+C)*x+D=0) :
        (A*x+(A*j+B))*x+((A*j+B)*j+C)=0 := by grind
    have quad (r s t : K) (u : (r*k+s)*k+t=0) (v : (r*l+s)*l+t=0)
        (w : (r*m+s)*m+t=0) : r=0 ∧ s=0 ∧ t=0 := by
      have z : r*(k+l)+s=0 := by grind
      have y : r*(k+m)+s=0 := by grind
      have zz : r*(l-m)=0 := by grind
      have zr : r=0 := by grind
      subst r; clear sub diff; have zs : s=0 := by grind
      subst s; grind
    have := quad _ _ _ (diff k (by grind) u) (diff l (by grind) v) (diff m (by grind) w)
    grind
  have := cubic _ _ _ _ (sub j (by grind) hj) (sub k (by grind) hk)
    (sub l (by grind) hl) (sub m (by grind) hm)
  unfold poly at hi
  grind

theorem rootAt (a b c d x y : K) (h : x*y=1)
    (t : (a*x+b*y+c)*((-b)*x+a*y+d)=1) :
    poly (-a*b) (a*d-b*c) (a*a-b*b+c*d-1) (b*d+a*c) (a*b) x=0 := by
  unfold poly; grind

def Same := (∀ p, A.On p ↔ B.On p) ∧ (∀ p q, A.Opp p q ↔ B.Opp p q)

theorem coincidence (S : Config K) (xs : List V) (nd : xs.Nodup) (len : 5 ≤ xs.length)
    (both : ∀ i ∈ xs, A.On (S.pt i) ∧ B.On (S.pt i)) : A.Same B := by
  obtain ⟨a,b,c,d,n,h⟩ := A.changeCoords B
  let g := fun i => A.X (S.pt i)
  have nx : (xs.map g).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ nd
    exact fun {i j} mi mj ne e => ne (S.inj (A.inject (both i mi).1 (both j mj).1 e))
  have roots (x : K) (m : x ∈ xs.map g) :
      poly (-a*b) (a*d-b*c) (a*a-b*b+c*d-1) (b*d+a*c) (a*b) x=0 := by
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp m
    obtain ⟨u,v⟩ := both i mi
    unfold On at v
    rw [(h _).1,(h _).2] at v
    exact rootAt _ _ _ _ _ _ u v
  have l : 5 ≤ (xs.map g).length := by simpa
  generalize xs.map g = ys at roots nx l
  match ys with
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => simp at l
  | i::j::k::r::s::rest =>
    have u := fiveRoots (i:=i) (j:=j) (k:=k) (l:=r) (m:=s)
      (by simp at nx ⊢; grind) (roots i (by simp)) (roots j (by simp))
      (roots k (by simp)) (roots r (by simp)) (roots s (by simp))
    have z : c=0 ∧ d=0 := by grind
    constructor
    · intro p; unfold On; rw [(h p).1,(h p).2]; grind
    · intro p q; unfold Opp; rw [(h p).1,(h p).2,(h q).1,(h q).2]; grind
end Chart

theorem composeChart (u v t w : K) (q : Pt K) (n : u^2+v^2 ≠ 0)
    (m : (1+t*t)*w^2 ≠ 0) :
    ∃ A : Chart K, ∀ p, (A.X p,A.Y p) = Rotate t w (frame u v q p) := by
  let a := (u-t*v)*w
  let b := (v+t*u)*w
  have nz : a^2+b^2 ≠ 0 := by
    have eq : a^2+b^2=(u^2+v^2)*((1+t*t)*w^2) := by unfold a b; grind
    rw [eq]; grind
  refine ⟨⟨a,b,-a*q.1-b*q.2-w,-b*q.1+a*q.2-t*w,nz⟩,fun p => ?_⟩
  apply Prod.ext <;> simp only [Chart.X,Chart.Y,Rotate,frame,a,b] <;> grind

def total (f : V → Nat) : List V → Nat
  | [] => 0
  | a::xs => f a + total f xs

theorem handshake (R : V → V → Prop) (sym : ∀ i j, R i j → R j i)
    (irr : ∀ i, ¬ R i i) (xs : List V) :
    total (fun i => size (R i) xs) xs = 2*sides R xs := by
  induction xs with
  | nil => simp [total,sides]
  | cons a xs ih =>
    have step (ys : List V) :
        total (fun i => size (R i) (a::xs)) ys =
        total (fun i => size (R i) xs) ys + size (R a) ys := by
      induction ys with
      | nil => simp [total,size]
      | cons b ys h =>
        simp only [total,h]
        have e : R b a ↔ R a b := ⟨sym b a,sym a b⟩
        by_cases u : R a b <;> simp [size,e,u] <;> omega
    rw [total,step,ih,sides]
    have eq : size (R a) (a::xs)=size (R a) xs := by simp [size,irr]
    rw [eq]; unfold size; omega

theorem degree17 (R : V → V → Prop) (sym : ∀ i j, R i j → R j i)
    (irr : ∀ i, ¬ R i i) (xs : List V) (l : xs.length=35) (big : 290 ≤ sides R xs) :
    ∃ i ∈ xs, 17 ≤ size (R i) xs := by
  apply Classical.byContradiction
  intro no
  have bound (ys : List V) (sub : ys ⊆ xs) :
      total (fun i => size (R i) xs) ys ≤ 16*ys.length := by
    induction ys with
    | nil => simp [total]
    | cons a ys ih =>
      have u := ih (fun i m => sub (by simp [m]))
      have n : ¬17 ≤ size (R a) xs := fun h => no ⟨a,sub (by simp),h⟩
      rw [total,List.length_cons]; omega
  have := bound xs (fun _ m => m)
  rw [handshake R sym irr,l] at this; omega

def Large (S : Config K) (A : Chart K) := 21 ≤ size (fun i => A.On (S.pt i)) all
theorem overlap (P Q : V → Prop) (xs : List V) :
    size P xs + size Q xs ≤ xs.length + size (fun i => P i ∧ Q i) xs := by
  induction xs with
  | nil => simp [size]
  | cons a xs ih =>
    unfold size at *
    by_cases p : P a <;> by_cases q : Q a <;> simp [p,q] at ih ⊢ <;> omega

theorem largeSame (S : Config K) {A B : Chart K} (a : Large S A) (b : Large S B) :
    A.Same B := by
  let P := fun i => A.On (S.pt i)
  let Q := fun i => B.On (S.pt i)
  have h := overlap P Q all
  have l : all.length=37 := List.length_finRange
  change 21 ≤ size P all at a
  change 21 ≤ size Q all at b
  have n : 5 ≤ size (fun i => P i ∧ Q i) all := by omega
  apply A.coincidence B S _ ((List.nodup_finRange _).filter _) n
  intro i m; have z := (List.mem_filter.mp m).2; simp at z; exact z

theorem away (p : V → Pt K) (gen : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    noncol (p i) (p j) (p k)) (xs : List V) (n : xs.Nodup) (l : 3 ≤ xs.length) :
    ∃ i ∈ xs, (p i).1 ≠ 0 := by
  match xs with
  | [] | [_] | [_,_] => simp at l
  | a::b::c::rest =>
    simp at n
    have m := gen a b c n.1.1 n.1.2.1 n.2.1.1
    unfold noncol at m
    by_cases h : (p a).1=0
    · by_cases j : (p b).1=0
      · exact ⟨c,by simp,by grind⟩
      · exact ⟨b,by simp,j⟩
    · exact ⟨a,by simp,h⟩

def Dense (S : Config K) (c e : V) := c ≠ e ∧ 290 ≤ sides (link S c e) (others c e)

variable [IsCharP K 0] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem denseChartBound (S : Config K) (root : ∀ z : K, 0 < z → ∃ w, w*w=z)
    {c e : V} (dense : Dense S c e) :
    ∃ A : Chart K, (∃ n : Nat, 19 ≤ n ∧ n+2 ≤ size (fun i => A.On (S.pt i)) all ∧
      2*sides (link S c e) (others c e) + 2*n*(35-n) ≤ 1190) ∧ A.Opp (S.pt c) (S.pt e) ∧ A.On (S.pt c) ∧ A.On (S.pt e) := by
  obtain ⟨ne,big⟩ := dense
  have sym (i j : V) : link S c e i j → link S c e j i := by
    rintro ⟨r,h,k⟩
    exact ⟨r,swapEdge (S.rotate h),swapEdge (S.rotate k)⟩
  have irr (i : V) : ¬link S c e i i := by
    rintro ⟨r,h,_⟩; exact ((S.spec _ _ _ _).mp h).1.1 rfl
  obtain ⟨a,ma,deg⟩ := degree17 _ sym irr _ (otherLen ne) big
  let ys := (others c e).filter (fun j => decide (link S c e a j))
  change 17 ≤ ys.length at deg
  have ny : ys.Nodup := ((nd c).erase e).filter _
  have memY (j : V) (m : j ∈ ys) : j ∈ others c e ∧ link S c e a j :=
    ⟨(List.mem_filter.mp m).1,of_decide_eq_true (List.mem_filter.mp m).2⟩
  obtain ⟨T,s,sim,tc,te,gen,u,v,eqT,nz⟩ := normalizeExplicit _ _ (S.sep c e ne)
  let p := fun i => T (S.pt i)
  have g (i j k : V) (a : i ≠ j) (b : i ≠ k) (d : j ≠ k) :=
    gen _ _ _ (S.general i j k a b d)
  have y (i : V) (m : i ∈ others c e) : (p i).2 ≠ 0 := by
    obtain ⟨h,k⟩ := otherMem.mp m
    have n := g c e i ne (Ne.symm k) (Ne.symm h)
    rw [tc,te] at n
    simp only [noncol] at n
    unfold p; grind
  obtain ⟨b,mb,xb⟩ := away p g ys ny (by omega)
  let L := ((p b).1*(p b).1-(p b).2*(p b).2-1)/((p b).1*(p b).2)
  have hb : locus L (p b) := by have := y b (memY b mb).1; unfold locus L; grind
  have ha : locus L (p a) := transfer (locusNZ (y b (memY b mb).1) hb) hb
    (linkEq S ne sim tc te (memY b mb).2).symm
  have hy (j : V) (m : j ∈ ys) : locus L (p j) :=
    transfer (locusNZ (y a ma) ha) ha (linkEq S ne sim tc te (memY j m).2)
  obtain ⟨U,r,su,hu,t,w,eqU,eqR⟩ := toRectExplicit L root
  obtain ⟨A,hA⟩ := composeChart u v t w (S.pt e) nz (eqR ▸ su.1)
  rw [← eqT,← eqU] at hA
  have xx (i : V) : A.X (S.pt i)=(U (p i)).1 := congrArg Prod.fst (hA (S.pt i))
  have yy (i : V) : A.Y (S.pt i)=(U (p i)).2 := congrArg Prod.snd (hA (S.pt i))
  have on (i : V) (h : locus L (p i)) : A.On (S.pt i) := by
    unfold Chart.On; rw [xx,yy]; exact hu _ h
  have hc := on c (by simp only [p,tc,locus]; grind)
  have he := on e (by simp only [p,te,locus]; grind)
  refine ⟨A,?_,?_,hc,he⟩
  · let Q := fun i => locus L (p i)
    let zs := (others c e).filter (fun i => decide (Q i))
    have cl : ∀ i ∈ others c e, ∀ j ∈ others c e, link S c e i j → (Q i ↔ Q j) := by
      intro i mi j mj h
      have eq := linkEq S ne sim tc te h
      exact ⟨fun u => transfer (locusNZ (y i mi) u) u eq,
        fun u => transfer (locusNZ (y j mj) u) u eq.symm⟩
    have sub : (a::ys) ⊆ zs := by
      intro i m
      apply List.mem_filter.mpr
      rcases List.mem_cons.mp m with rfl|u
      · exact ⟨ma,_root_.decide_eq_true ha⟩
      · exact ⟨(memY i u).1,_root_.decide_eq_true (hy i u)⟩
    have ndy : (a::ys).Nodup := List.nodup_cons.mpr ⟨fun m => irr a (memY a m).2,ny⟩
    have lz : 19 ≤ zs.length := by
      have u := ndy.length_le_of_subset sub
      rw [List.length_cons] at u
      by_cases h : zs.length=18
      · change size Q (others c e) = 18 at h
        have n := sizes Q (others c e)
        rw [otherLen ne,h] at n
        have m : size (fun i => ¬Q i) (others c e) = 17 := by omega
        have z := sideBound _ _ _ cl
        rw [h,m,otherLen ne] at z
        omega
      · omega
    have n : (c::e::zs).Nodup := by
      have nc (j : V) (m : j ∈ zs) := otherMem.mp (List.mem_filter.mp m).1
      have nzs : zs.Nodup := ((nd c).erase e).filter _
      simp only [List.nodup_cons,List.mem_cons]
      exact ⟨by grind,by grind,nzs⟩
    let P := fun i => A.On (S.pt i)
    have incl : (c::e::zs) ⊆ all.filter (fun i => decide (P i)) := by
      intro i mi
      apply List.mem_filter.mpr
      refine ⟨List.mem_finRange _,_root_.decide_eq_true ?_⟩
      simp only [List.mem_cons] at mi
      rcases mi with rfl|rfl|m
      · exact hc
      · exact he
      · exact on _ (of_decide_eq_true (List.mem_filter.mp m).2)
    refine ⟨zs.length,lz,?_,?_⟩
    · exact Nat.le_trans (by simp : zs.length+2 ≤ (c::e::zs).length) (n.length_le_of_subset incl)
    · have h := sideBound _ _ _ cl
      have m := sizes Q (others c e)
      rw [otherLen ne] at h m
      have subEq : 35-size Q (others c e) = size (fun i => ¬Q i) (others c e) := by omega
      change 2*sides _ _ + 2*size Q (others c e)*(35-size Q (others c e)) ≤ 1190
      rw [subEq]; omega
  · unfold Chart.Opp
    rw [xx,xx,yy,yy]; simp only [p,tc,te,eqU,Rotate]; grind

theorem denseChart (S : Config K) (root : ∀ z : K, 0 < z → ∃ w, w*w=z)
    {c e : V} (dense : Dense S c e) :
    ∃ A : Chart K, Large S A ∧ A.Opp (S.pt c) (S.pt e) ∧ A.On (S.pt c) ∧ A.On (S.pt e) := by
  obtain ⟨A,⟨n,l,h,_⟩,o⟩ := denseChartBound S root dense
  exact ⟨A,Nat.le_trans (by omega : 21 ≤ n+2) h,o⟩

#print axioms denseChart

/-- The same chart works for every dense completion pair. -/
theorem commonChart (S : Config K) (root : ∀ z : K, 0 < z → ∃ w, w*w=z)
    {c e : V} (h : Dense S c e) :
    ∃ A : Chart K, Large S A ∧ ∀ i j, Dense S i j →
      A.Opp (S.pt i) (S.pt j) ∧ A.On (S.pt i) ∧ A.On (S.pt j) := by
  obtain ⟨A,a,_⟩ := denseChart S root h
  refine ⟨A,a,fun i j d => ?_⟩
  obtain ⟨B,b,o,l,r⟩ := denseChart S root d
  have eq := largeSame S a b
  exact ⟨(eq.2 _ _).mpr o,(eq.1 _).mpr l,(eq.1 _).mpr r⟩

omit [IsCharP K 0] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem disjointOpp (S : Config K) (A : Chart K) {i j k l : V}
    (ij : i < j) (kl : k < l) (ne : (i,j) ≠ (k,l))
    (p : A.Opp (S.pt i) (S.pt j)) (q : A.Opp (S.pt k) (S.pt l)) :
    i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l := by
  unfold Chart.Opp at p q
  have u : i=k → j=l := by intro e; subst k; exact S.inj (A.unique (by grind) (by grind))
  have v : j=l → i=k := by intro e; subst l; exact S.inj (A.unique (by grind) (by grind))
  have w : i=l → j=k := by intro e; subst l; exact S.inj (A.unique (by grind) (by grind))
  have z : j=k → i=l := by intro e; subst k; exact S.inj (A.unique (by grind) (by grind))
  grind

def ends : List (V × V) → List V
  | [] => []
  | (a,b)::xs => a::b::ends xs

theorem endsLen (xs : List (V × V)) : (ends xs).length=2*xs.length := by
  induction xs with
  | nil => rfl
  | cons p xs ih => obtain ⟨i,j⟩ := p; simp [ends,ih]; omega

theorem endsMem {i : V} {xs : List (V × V)} (m : i ∈ ends xs) :
    ∃ p ∈ xs, i=p.1 ∨ i=p.2 := by
  induction xs with
  | nil => simp [ends] at m
  | cons p xs ih =>
    obtain ⟨a,b⟩ := p
    simp only [ends,List.mem_cons] at m
    rcases m with h|h|h
    · exact ⟨_,List.mem_cons_self,.inl h⟩
    · exact ⟨_,List.mem_cons_self,.inr h⟩
    · obtain ⟨q,n,u⟩ := ih h
      exact ⟨q,List.mem_cons_of_mem _ n,u⟩

theorem matching (S : Config K) (root : ∀ z : K, 0 < z → ∃ w, w*w=z)
    (xs : List (V × V)) (nd : xs.Nodup)
    (h : ∀ p ∈ xs, p.1 < p.2 ∧ Dense S p.1 p.2) : (ends xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons p xs ih =>
    obtain ⟨a,b⟩ := p
    obtain ⟨lt,u⟩ := h (a,b) List.mem_cons_self
    obtain ⟨A,_,g⟩ := commonChart S root u
    obtain ⟨n,d⟩ := List.nodup_cons.mp nd
    have r (q : V × V) (m : q ∈ xs) := h q (List.mem_cons_of_mem _ m)
    have away (i : V) (m : i ∈ ends xs) : a ≠ i ∧ b ≠ i := by
      obtain ⟨⟨j,k⟩,mj,e⟩ := endsMem m
      obtain ⟨l,v⟩ := r (j,k) mj
      have dis := disjointOpp S A lt l (by intro eq; rw [eq] at n; exact n mj)
        (g a b u).1 (g j k v).1
      simp only at e; grind
    simp only [ends,List.nodup_cons,List.mem_cons]
    exact ⟨fun m => m.elim (fun e => u.1 e) (fun k => (away a k).1 rfl),
      fun k => (away b k).2 rfl,ih d r⟩

theorem atMost18 (S : Config K) (root : ∀ z : K, 0 < z → ∃ w, w*w=z)
    (xs : List (V × V)) (nd : xs.Nodup)
    (h : ∀ p ∈ xs, p.1 < p.2 ∧ Dense S p.1 p.2) : xs.length ≤ 18 := by
  have z := (matching S root xs nd h).length_le_of_subset
    (show ends xs ⊆ all from fun _ _ => List.mem_finRange _)
  rw [endsLen,all,List.length_finRange] at z
  omega

#print axioms Chart.coincidence
#print axioms commonChart
#print axioms matching
#print axioms atMost18
end
end Sites827.Rect
namespace Sites827.Rect
open Plane827 HullLoss827 Lean.Grind
noncomputable section
open Classical
set_option maxHeartbeats 700000
variable {K : Type} [Field K]

def Chart.coord (A : Chart K) (p : Pt K) : Pt K := (A.X p,A.Y p)
theorem Chart.sim (A : Chart K) : Similar A.coord (A.u^2+A.v^2) := by
  refine ⟨A.nz,fun p q => ?_⟩
  simp only [Chart.coord,Chart.X,Chart.Y,d]; grind

def sqParam (S : Config K) (A : Chart K) (i : V) := A.X (S.pt i) ^ 2

theorem repeatedParam (S : Config K) (A : Chart K) {i j : V} (hi : A.On (S.pt i))
    (hj : A.On (S.pt j)) (ne : i ≠ j) (eq : sqParam S A i=sqParam S A j) :
    A.Opp (S.pt i) (S.pt j) := by
  have n : A.X (S.pt i) ≠ A.X (S.pt j) := fun h => ne (S.inj (A.inject hi hj h))
  unfold sqParam at eq
  have z : A.X (S.pt i)+A.X (S.pt j)=0 := by
    have e : (A.X (S.pt i)-A.X (S.pt j))*(A.X (S.pt i)+A.X (S.pt j))=0 := by grind
    grind
  unfold Chart.On at hi hj
  exact ⟨z,by grind⟩

/-- Keep one representative for each parameter and exhibit every duplicate
as a disjoint pair. The list is allowed to be a proper subset of the sites. -/
theorem representatives (S : Config K) (A : Chart K) (xs : List V) (nd : xs.Nodup)
    (onC : ∀ i ∈ xs, A.On (S.pt i)) :
    ∃ ys : List V, ∃ ps : List (V × V),
      ys ⊆ xs ∧ ys.Nodup ∧ (ys.map (sqParam S A)).Nodup ∧
      (ends ps).Nodup ∧ ends ps ⊆ xs ∧ (∀ p ∈ ps, A.Opp (S.pt p.1) (S.pt p.2)) ∧
      ys.length + ps.length = xs.length := by
  suffices aux : ∀ n : Nat, xs.length = n → ∃ ys : List V, ∃ ps : List (V × V),
      ys ⊆ xs ∧ ys.Nodup ∧ (ys.map (sqParam S A)).Nodup ∧
      (ends ps).Nodup ∧ ends ps ⊆ xs ∧ (∀ p ∈ ps, A.Opp (S.pt p.1) (S.pt p.2)) ∧
      ys.length + ps.length = xs.length from aux _ rfl
  intro n
  induction n using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    intro hn; subst n
    have recStep := fun (zs : List V) (lt : zs.length < xs.length) (nz : zs.Nodup) (h : ∀ i ∈ zs, A.On (S.pt i)) => ih _ lt zs nz h rfl
    match xs with
    | [] => exact ⟨[],[],by simp [ends]⟩
    | i::us =>
      obtain ⟨ni,nu⟩ := List.nodup_cons.mp nd
      have u (j : V) (m : j ∈ us) := onC j (List.mem_cons_of_mem _ m)
      have vi := onC i List.mem_cons_self
      by_cases ex : ∃ j ∈ us, sqParam S A i=sqParam S A j
      · obtain ⟨j,mj,eq⟩ := ex
        have ij : i ≠ j := by intro h; exact ni (h.symm ▸ mj)
        have op := repeatedParam S A vi (u j mj) ij eq
        have l := List.length_erase_of_mem mj
        have lt : (us.erase j).length < (i::us).length := by simp; omega
        obtain ⟨ys,ps,sub,ny,sy,np,sp,opp,len⟩ :=
          recStep (us.erase j) lt (nu.erase _) (fun k m => u k (List.mem_of_mem_erase m))
        have no (k : V) (m : k ∈ us.erase j) : i ≠ k ∧ j ≠ k := by
          have h := nu.mem_erase_iff.mp m
          exact ⟨fun e => ni (e.symm ▸ h.2),Ne.symm h.1⟩
        refine ⟨i::ys,(i,j)::ps,?_,?_,?_,?_,?_,?_,?_⟩
        · exact List.cons_subset_cons _ (fun _ m => List.mem_of_mem_erase (sub m))
        · exact List.nodup_cons.mpr ⟨fun m => (no i (sub m)).1 rfl,ny⟩
        · rw [List.map_cons,List.nodup_cons]
          refine ⟨?_,sy⟩
          intro h
          obtain ⟨k,mk,e⟩ := List.mem_map.mp h
          have nk := no k (sub mk)
          have ok := repeatedParam S A vi (u k (List.mem_of_mem_erase (sub mk))) nk.1 e.symm
          unfold Chart.Opp at op ok
          exact nk.2 (S.inj (A.unique (by grind) (by grind)))
        · simp only [ends,List.nodup_cons,List.mem_cons]
          exact ⟨fun h => h.elim ij (fun m => (no i (sp m)).1 rfl),
            fun m => (no j (sp m)).2 rfl,np⟩
        · rw [ends]; apply List.cons_subset_cons
          intro k m
          rcases List.mem_cons.mp m with rfl|h
          · exact mj
          · exact List.mem_of_mem_erase (sp h)
        · intro p m
          rcases List.mem_cons.mp m with rfl|h
          · exact op
          · exact opp _ h
        · have := List.length_pos_of_mem mj; simp; omega
      · obtain ⟨ys,ps,sub,ny,sy,np,sp,opp,len⟩ := recStep us (by simp) nu u
        refine ⟨i::ys,ps,List.cons_subset_cons _ sub,List.nodup_cons.mpr ⟨fun m => ni (sub m),ny⟩,
          ?_,np,fun _ m => List.mem_cons_of_mem _ (sp m),opp,by simp; omega⟩
        rw [List.map_cons,List.nodup_cons]
        refine ⟨?_,sy⟩
        intro h
        obtain ⟨k,mk,e⟩ := List.mem_map.mp h
        exact ex ⟨k,sub mk,e.symm⟩

variable [IsCharP K 0] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem rainbow19 (S : Config K) (A : Chart K) (xs : List V) (nd : xs.Nodup)
    (onC : ∀ i ∈ xs, A.On (S.pt i)) (uniq : (xs.map (sqParam S A)).Nodup)
    (len : 19 ≤ xs.length) :
    ∃ zs : List V, zs ⊆ xs ∧ zs.Nodup ∧ zs.length=5 ∧ ¬S.witness zs := by
  let x := fun i => A.X (S.pt i)
  let y := fun i => A.Y (S.pt i)
  obtain ⟨ys,sub,ny,ly,side⟩ := half xs nd (fun i => 1 ≤ x i ^ 2)
  have size : 10 ≤ ys.length := by omega
  have inv (i : V) (m : i ∈ ys) : x i * y i = 1 := onC i (sub m)
  have inj (i : V) (m : i ∈ ys) (j : V) (n : j ∈ ys) (u : x i ^ 2 = x j ^ 2) : i=j :=
    mapUniq _ _ uniq (sub m) (sub n) u
  rcases side with lo|hi
  · obtain ⟨a,b,c,d,e,t,n,h⟩ := selectWithin (fun i => x i ^ 2) ys ny size lo inj
    exact ⟨_,fun _ m => sub (t m),n,rfl,rainbowWithin S A.sim (fun i m => inv i (t m)) h⟩
  · have iy (i : V) (m : i ∈ ys) (j : V) (n : j ∈ ys) (u : y i ^ 2 = y j ^ 2) : i=j := by
      apply inj i m j n
      have := inv i m; have := inv j n; grind
    obtain ⟨a,b,c,d,e,t,n,h⟩ := selectWithin (fun i => y i ^ 2) ys ny size
      (fun i m => dual _ _ (inv i m) (hi i m)) iy
    let U := fun p => (A.Y p,A.X p)
    have su : Similar U (A.u^2+A.v^2) := by
      refine ⟨A.nz,fun p q => ?_⟩
      rw [← A.sim.2]; simp only [U,Chart.coord,Plane827.d]; grind
    refine ⟨_,fun _ m => sub (t m),n,rfl,rainbowWithin S su ?_ h⟩
    intro i m
    change y i * x i=1
    have := inv i (t m); grind

def Paired (S : Config K) (A : Chart K) (xs : List V) (ps : List (V × V)) :=
  (ends ps).Nodup ∧ ends ps ⊆ xs ∧ ∀ p ∈ ps, A.Opp (S.pt p.1) (S.pt p.2)

/-- A counterexample with k sites on the curve contains at least k−18
disjoint antipodal pairs within those sites. -/
theorem antipodalBound (S : Config K) (bad : S.Counter) (A : Chart K)
    (xs : List V) (nd : xs.Nodup) (onC : ∀ i ∈ xs, A.On (S.pt i)) :
    ∃ ps, Paired S A xs ps ∧ xs.length ≤ 18 + ps.length ∧ 2*ps.length ≤ xs.length := by
  obtain ⟨ys,ps,sub,ny,sy,np,sp,opp,len⟩ := representatives S A xs nd onC
  have small : ys.length ≤ 18 := by
    by_cases h : 19 ≤ ys.length
    · obtain ⟨zs,_,n,l,no⟩ := rainbow19 S A ys ny (fun i m => onC i (sub m)) sy h
      exact False.elim (no (bad zs n l))
    · omega
  have cap := np.length_le_of_subset sp
  rw [endsLen] at cap
  exact ⟨ps,⟨np,sp,opp⟩,by omega,cap⟩

def sitesOn (S : Config K) (A : Chart K) :=
  all.filter (fun i => decide (A.On (S.pt i)))

theorem denseTriplet (S : Config K) (bad : S.Counter)
    (root : ∀ z : K, 0 < z → ∃ w, w*w=z) {c e : V} (dense : Dense S c e) :
    ∃ A : Chart K, Large S A ∧ A.Opp (S.pt c) (S.pt e) ∧
      ∃ ps, Paired S A (sitesOn S A) ps ∧ 3 ≤ ps.length := by
  obtain ⟨A,a,o,_⟩ := denseChart S root dense
  obtain ⟨ps,p,b,_⟩ := antipodalBound S bad A (sitesOn S A) ((List.nodup_finRange _).filter _)
    (fun _ m => of_decide_eq_true (List.mem_filter.mp m).2)
  change 21 ≤ (sitesOn S A).length at a
  exact ⟨A,a,o,ps,p,by omega⟩

#print axioms rainbow19
#print axioms antipodalBound
#print axioms denseTriplet

section
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem oppositeLink (S : Config K) (A : Chart K) (xs : List V)
    (onC : ∀ i ∈ xs, A.On (S.pt i)) {c e : V} (mc : c ∈ xs) (me : e ∈ xs)
    (o : A.Opp (S.pt c) (S.pt e)) {a b : V} (ma : a ∈ xs) (mb : b ∈ xs)
    (ua : a ∈ others c e) (ub : b ∈ others c e) (ab : a ≠ b) : link S c e a b := by
  obtain ⟨ae,ac⟩ := otherMem.mp ua
  obtain ⟨be,bc⟩ := otherMem.mp ub
  obtain ⟨r,h⟩ := S.existence a b c ⟨ab,ac,bc⟩
  obtain ⟨t,k⟩ := S.existence a b e ⟨ab,ae,be⟩
  have eq : (A.coord (S.pt c)).1^2=(A.coord (S.pt e)).1^2 := by
    have := o.1; simp only [Chart.coord]; grind
  have u := measuredWithin S A.sim (xs:=xs) onC ⟨ma,mb,mc⟩ h
  have v := measuredWithin S A.sim (xs:=xs) onC ⟨ma,mb,me⟩ k
  rw [eq] at u
  have z : r=t := by have := A.nz; grind
  subst t; exact ⟨r,h,k⟩

theorem cliqueCount (R : V → V → Prop) (P : V → Prop) (xs : List V)
    (nd : xs.Nodup) (cl : ∀ i ∈ xs, ∀ j ∈ xs, P i → P j → i ≠ j → R i j) :
    size P xs * (size P xs - 1) ≤ 2*sides R xs := by
  induction xs with
  | nil => simp [size,sides]
  | cons a xs ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp nd
    have u := ih d (fun i m j k => cl _ (List.mem_cons_of_mem _ m) _ (List.mem_cons_of_mem _ k))
    rw [sides]
    change _ ≤ 2*(size (R a) xs + sides R xs)
    by_cases h : P a
    · have l : size P xs ≤ size (R a) xs := by
        apply subSize
        intro j m p
        exact cl a List.mem_cons_self _ (List.mem_cons_of_mem _ m) h p (fun e => n (e.symm ▸ m))
      have e : size P (a::xs)=size P xs+1 := by simp [size,h]
      rw [e,Nat.add_sub_cancel]
      have id (k : Nat) : (k+1)*k=k*(k-1)+2*k := by
        cases k with
        | zero => rfl
        | succ k => simp only [Nat.add_sub_cancel,Nat.add_mul,Nat.mul_add]; omega
      rw [id]; omega
    · have e : size P (a::xs)=size P xs := by simp [size,h]
      rw [e]; omega

theorem oppositeSides (S : Config K) (A : Chart K) (xs : List V) (nd : xs.Nodup)
    (onC : ∀ i ∈ xs, A.On (S.pt i)) {c e : V} (mc : c ∈ xs) (me : e ∈ xs)
    (o : A.Opp (S.pt c) (S.pt e)) :
    (xs.length-2)*(xs.length-3) ≤ 2*sides (link S c e) (others c e) := by
  let P := fun i => i ∈ xs
  have lower : xs.length-2 ≤ size P (others c e) := by
    let ys := (xs.erase c).erase e
    have ny : ys.Nodup := (nd.erase c).erase e
    have l : xs.length-2 ≤ ys.length := by
      unfold ys
      have := List.length_erase_of_mem mc
      by_cases m : e ∈ xs.erase c
      · rw [List.length_erase_of_mem m]; omega
      · rw [List.erase_of_not_mem m]; omega
    apply Nat.le_trans l
    apply ny.length_le_of_subset
    intro i m
    obtain ⟨ie,j⟩ := (nd.erase c).mem_erase_iff.mp m
    obtain ⟨ic,mi⟩ := nd.mem_erase_iff.mp j
    apply List.mem_filter.mpr; exact ⟨otherMem.mpr ⟨ie,ic⟩,by simp [P,mi]⟩
  exact Nat.le_trans (Nat.mul_le_mul lower (show xs.length-3 ≤ size P (others c e)-1 by omega))
    (cliqueCount _ P _ ((Sites827.nd c).erase e)
      (fun _ ua _ ub ma mb => oppositeLink S A xs onC mc me o ma mb ua ub))
end

theorem endsBoth {p : V × V} {ps : List (V × V)} (n : (ends ps).Nodup) (m : p ∈ ps) :
    p.1 ∈ ends ps ∧ p.2 ∈ ends ps ∧ p.1 ≠ p.2 := by
  induction ps with
  | nil => simp at m
  | cons q ps ih =>
    obtain ⟨i,j⟩ := q
    simp only [ends,List.nodup_cons,List.mem_cons] at n
    rcases List.mem_cons.mp m with rfl|u
    · simp [ends]; grind
    · obtain ⟨a,b,c⟩ := ih n.2.2 u
      simp [ends,a,b,c]

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pairedSides (S : Config K) (A : Chart K) (xs : List V) (nd : xs.Nodup)
    (onC : ∀ i ∈ xs, A.On (S.pt i)) {ps : List (V × V)} (h : Paired S A xs ps)
    (p : V × V) (m : p ∈ ps) :
    (xs.length-2)*(xs.length-3) ≤ 2*sides (link S p.1 p.2) (others p.1 p.2) := by
  obtain ⟨i,j,_⟩ := endsBoth h.1 m
  exact oppositeSides S A xs nd onC (h.2.1 i) (h.2.1 j) (h.2.2 p m)

theorem denseForcesThree (S : Config K) (bad : S.Counter)
    (root : ∀ z : K, 0 < z → ∃ w, w*w=z) {c e : V} (dense : Dense S c e) :
    ∃ A : Chart K, Large S A ∧ A.Opp (S.pt c) (S.pt e) ∧
      ∃ ps, Paired S A (sitesOn S A) ps ∧ 3 ≤ ps.length ∧
        ∀ p ∈ ps, 171 ≤ sides (link S p.1 p.2) (others p.1 p.2) := by
  obtain ⟨A,a,o,ps,h,l⟩ := denseTriplet S bad root dense
  refine ⟨A,a,o,ps,h,l,fun p m => ?_⟩
  have b := pairedSides S A (sitesOn S A) ((List.nodup_finRange _).filter _)
    (fun _ u => of_decide_eq_true (List.mem_filter.mp u).2) h p m
  change 21 ≤ (sitesOn S A).length at a
  have := Nat.le_trans (Nat.mul_le_mul (show 19 ≤ (sitesOn S A).length-2 by omega)
    (show 18 ≤ (sitesOn S A).length-3 by omega)) b
  omega

theorem nineDense (S : Config K) (bad : S.Counter) (A : Chart K)
    (xs : List V) (nd : xs.Nodup) (onC : ∀ i ∈ xs, A.On (S.pt i)) (l : 27 ≤ xs.length) :
    ∃ ps, Paired S A xs ps ∧ 9 ≤ ps.length ∧
      ∀ p ∈ ps, Dense S p.1 p.2 ∧ 300 ≤ sides (link S p.1 p.2) (others p.1 p.2) := by
  obtain ⟨ps,h,n,_⟩ := antipodalBound S bad A xs nd onC
  refine ⟨ps,h,by omega,fun p m => ?_⟩
  have b := pairedSides S A xs nd onC h p m
  have := Nat.le_trans (Nat.mul_le_mul (show 25 ≤ xs.length-2 by omega)
    (show 24 ≤ xs.length-3 by omega)) b
  exact ⟨⟨(endsBoth h.1 m).2.2,by omega⟩,by omega⟩

#print axioms pairedSides
#print axioms denseForcesThree
#print axioms nineDense
end
end Sites827.Rect
namespace Sites827.Rect
open Plane827 HullLoss827 Lean.Grind
noncomputable section
open Classical
set_option maxHeartbeats 900000
variable {K : Type} [Field K]
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

/-- The shared parameter need not be the largest. -/
theorem sharedTie {a b c d x y : K} (l : 1 ≤ a) (h : a < b) (i : b < c) (j : c < d)
    (px : 1 ≤ x) (py : 1 ≤ y)
    (u : F a d x = F b c x) (v : F a d y = F b c y) : x=y := by
  unfold F at u v
  by_cases eq : a*d=b*c
  · rw [eq] at u
    exact False.elim (spread l h i j eq (by grind))
  exact crossUnique (OrderedRing.mul_pos (show 0 < a by grind) (show 0 < d by grind))
    (OrderedRing.mul_pos (show 0 < b by grind) (show 0 < c by grind))
    (by grind) (by grind) eq (by grind)

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem avoidFour (xs : List K) (nd : xs.Nodup) (len : 5 ≤ xs.length)
    (p q r s : K → Prop)
    (hp : ∀ i ∈ xs, ∀ j ∈ xs, p i → p j → i=j)
    (hq : ∀ i ∈ xs, ∀ j ∈ xs, q i → q j → i=j)
    (hr : ∀ i ∈ xs, ∀ j ∈ xs, r i → r j → i=j)
    (hs : ∀ i ∈ xs, ∀ j ∈ xs, s i → s j → i=j) :
    ∃ i ∈ xs, ¬p i ∧ ¬q i ∧ ¬r i ∧ ¬s i := by
  obtain ⟨ys,a,n,l,u⟩ := avoid xs nd p hp
  obtain ⟨zs,b,m,k,v⟩ := avoid ys n q (fun i mi j mj => hq i (a mi) j (a mj))
  obtain ⟨ws,c,f,t,w⟩ := avoid zs m r (fun i mi j mj => hr i (a (b mi)) j (a (b mj)))
  obtain ⟨ls,d,_,z,g⟩ := avoid ws f s
    (fun i mi j mj => hs i (a (b (c mi))) j (a (b (c mj))))
  obtain ⟨i,h⟩ := List.exists_mem_of_ne_nil ls (by intro eq; rw [eq] at z; simp at z; omega)
  exact ⟨i,a (b (c (d h))),u _ (b (c (d h))),v _ (c (d h)),w _ (d h),g _ h⟩

theorem fourthChoice {a b c d e : K} (l : 1 ≤ a) (h : a < b) (i : b < c)
    (j : c < d) (k : d < e) (high : F a c d < F a b e)
    (xs : List K) (nd : xs.Nodup) (len : 5 ≤ xs.length) (range : ∀ x ∈ xs, c < x ∧ x ≤ d) :
    ∃ x ∈ xs, c < x ∧ x < e ∧ (values a b c x e).Nodup := by
  have lb : 1 ≤ b := by grind
  have lc : 1 ≤ c := by grind
  have le : 1 ≤ e := by grind
  have lo (x : K) (m : x ∈ xs) : 1 ≤ x := by have := range x m; grind
  obtain ⟨x,m,p,q,r,s⟩ := avoidFour xs nd len
    (fun x => F b c x = F a b e) (fun x => F b c x = F a c e)
    (fun x => F a e x = F b c x) (fun x => F a e x = F b c e)
    (fun x mx y my => uniqueHit lb lc (lo x mx) (lo y my))
    (fun x mx y my => uniqueHit lb lc (lo x mx) (lo y my))
    (fun x mx y my => sharedTie l h i (by grind) (lo x mx) (lo y my))
    (fun x mx y my => uniqueHit l le (lo x mx) (lo y my))
  have v := range x m
  have xe : x < e := by grind
  refine ⟨x,m,v.1,xe,distinct l h i v.1 xe ?_⟩
  have z : F a b e ≠ F a c x := by
    by_cases t : x=d
    · rw [t]; grind
    have := up l lc (lo x m) (show x<d by grind)
    grind
  unfold safe; rw [back a x e]; grind

theorem thirdChoice {a b c d e : K} (l : 1 ≤ a) (h : a < b) (i : b < c)
    (j : c < d) (k : d < e) (low : ¬F a c d < F a b e)
    (xs : List K) (nd : xs.Nodup) (len : 5 ≤ xs.length) (range : ∀ x ∈ xs, c ≤ x ∧ x < d) :
    ∃ x ∈ xs, b < x ∧ x < d ∧ (values a b x d e).Nodup := by
  have lb : 1 ≤ b := by grind
  have lc : 1 ≤ c := by grind
  have ld : 1 ≤ d := by grind
  have le : 1 ≤ e := by grind
  have lo (x : K) (m : x ∈ xs) : 1 ≤ x := by have := range x m; grind
  obtain ⟨x,m,p,q,r,s⟩ := avoidFour xs nd len
    (fun x => F a d x = F a b e) (fun x => F a e x = F b d x)
    (fun x => F b d x = F a d e) (fun x => F b e x = F a d e)
    (fun x mx y my => uniqueHit l ld (lo x mx) (lo y my))
    (fun x mx y my => sharedTie l h (by grind) k (lo x mx) (lo y my))
    (fun x mx y my => uniqueHit lb ld (lo x mx) (lo y my))
    (fun x mx y my => uniqueHit lb le (lo x mx) (lo y my))
  have v := range x m
  have bx : b < x := by grind
  refine ⟨x,m,bx,v.2,distinct l h bx v.2 k ?_⟩
  have z : F a b e ≠ F b x d := by
    have := upFirst l lc ld h
    by_cases t : x=c
    · rw [t]; grind
    have := upMid lb lc ld (show c<x by grind)
    grind
  unfold safe
  rw [back a x d,back a x e,back b x d,back b x e]
  rw [back b x d] at z; grind

theorem nineOrdered {a b c u v w z d e : K} (l : 1 ≤ a)
    (ab : a < b) (bc : b < c) (cu : c < u) (uv : u < v)
    (vw : v < w) (wz : w < z) (zd : z < d) (de : d < e) :
    (∃ x ∈ [u,v,w,z,d], c < x ∧ x < e ∧ (values a b c x e).Nodup) ∨
    (∃ x ∈ [c,u,v,w,z], b < x ∧ x < d ∧ (values a b x d e).Nodup) := by
  by_cases high : F a c d < F a b e
  · exact .inl (fourthChoice l ab bc (by grind) de high _ (by simp; grind) (by simp)
      (by simp; grind))
  · exact .inr (thirdChoice l ab bc (by grind) de high _ (by simp; grind) (by simp)
      (by simp; grind))

omit [Field K] in
theorem labelFive (g : V → K) {a b c d e : V} (h : g a < g b) (i : g b < g c)
    (j : g c < g d) (k : g d < g e) : [a,b,c,d,e].Nodup := by simp; grind

theorem selectNine (g : V → K) (xs : List V) (nd : xs.Nodup) (len : 9 ≤ xs.length)
    (lo : ∀ i ∈ xs, 1 ≤ g i) (inj : ∀ i ∈ xs, ∀ j ∈ xs, g i = g j → i=j) :
    ∃ a b c d e : V, [a,b,c,d,e] ⊆ xs ∧ [a,b,c,d,e].Nodup ∧
      (values (g a) (g b) (g c) (g d) (g e)).Nodup := by
  let le := fun i j => decide (g i ≤ g j)
  have perm := List.mergeSort_perm xs le
  have pair := List.pairwise_mergeSort (le:=le) (by intro a b c; simp [le];grind)
    (by intro a b; simp [le];grind) xs
  have sorted : (xs.mergeSort le).Pairwise (fun i j => g i < g j) := by
    apply List.Pairwise.imp_of_mem _ (pair.and (perm.nodup_iff.mpr nd))
    intro a b ha hb hh
    have u : g a ≤ g b := of_decide_eq_true hh.1
    have v := inj a (perm.mem_iff.mp ha) b (perm.mem_iff.mp hb)
    have w := hh.2
    grind
  generalize he : xs.mergeSort le = ys at sorted perm
  have size := perm.length_eq
  match ys with
  | [] | [_] | [_,_] | [_,_,_] => simp at size; omega
  | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_] | [_,_,_,_,_,_,_] | [_,_,_,_,_,_,_,_] =>
    simp at size; omega
  | a::b::c::u::v::w::z::d::e::rest =>
    simp only [List.pairwise_cons] at sorted
    have ab := sorted.1 b (by simp)
    have bc := sorted.2.1 c (by simp)
    have cu := sorted.2.2.1 u (by simp)
    have uv := sorted.2.2.2.1 v (by simp)
    have vw := sorted.2.2.2.2.1 w (by simp)
    have wz := sorted.2.2.2.2.2.1 z (by simp)
    have zd := sorted.2.2.2.2.2.2.1 d (by simp)
    have de := sorted.2.2.2.2.2.2.2.1 e (by simp)
    rcases nineOrdered (lo a (perm.mem_iff.mp (by simp))) ab bc cu uv vw wz zd de with
      ⟨x,m,h,i,t⟩|⟨x,m,h,i,t⟩
    · change x ∈ [u,v,w,z,d].map g at m
      obtain ⟨j,mj,rfl⟩ := List.mem_map.mp m
      refine ⟨a,b,c,j,e,?_,labelFive g ab bc h i,t⟩
      intro k mk; apply perm.mem_iff.mp; simp at mj mk ⊢; grind
    · change x ∈ [c,u,v,w,z].map g at m
      obtain ⟨j,mj,rfl⟩ := List.mem_map.mp m
      refine ⟨a,b,j,d,e,?_,labelFive g ab h i de,t⟩
      intro k mk; apply perm.mem_iff.mp; simp at mj mk ⊢; grind
theorem rainbow17 (S : Config K) (A : Chart K) (xs : List V) (nd : xs.Nodup)
    (onC : ∀ i ∈ xs, A.On (S.pt i)) (uniq : (xs.map (sqParam S A)).Nodup)
    (len : 17 ≤ xs.length) :
    ∃ zs : List V, zs ⊆ xs ∧ zs.Nodup ∧ zs.length=5 ∧ ¬S.witness zs := by
  let x := fun i => A.X (S.pt i)
  let y := fun i => A.Y (S.pt i)
  obtain ⟨ys,sub,ny,ly,side⟩ := half xs nd (fun i => 1 ≤ x i ^ 2)
  have size : 9 ≤ ys.length := by omega
  have inv (i : V) (m : i ∈ ys) : x i * y i = 1 := onC i (sub m)
  have inj (i : V) (m : i ∈ ys) (j : V) (n : j ∈ ys) (u : x i ^ 2 = x j ^ 2) : i=j :=
    mapUniq _ _ uniq (sub m) (sub n) u
  rcases side with lo|hi
  · obtain ⟨a,b,c,d,e,t,n,h⟩ := selectNine (fun i => x i ^ 2) ys ny size lo inj
    exact ⟨_,fun _ m => sub (t m),n,rfl,rainbowWithin S A.sim (fun i m => inv i (t m)) h⟩
  · have iy (i : V) (m : i ∈ ys) (j : V) (n : j ∈ ys) (u : y i ^ 2 = y j ^ 2) : i=j := by
      apply inj i m j n
      have := inv i m; have := inv j n; grind
    obtain ⟨a,b,c,d,e,t,n,h⟩ := selectNine (fun i => y i ^ 2) ys ny size
      (fun i m => dual _ _ (inv i m) (hi i m)) iy
    let U := fun p => (A.Y p,A.X p)
    have su : Similar U (A.u^2+A.v^2) := by
      refine ⟨A.nz,fun p q => ?_⟩
      rw [← A.sim.2]; simp only [U,Chart.coord,Plane827.d]; grind
    refine ⟨_,fun _ m => sub (t m),n,rfl,rainbowWithin S su ?_ h⟩
    intro i m
    change y i * x i=1
    have := inv i (t m); grind

/-- The selected five sites lie in xs, regardless of any sites outside it. -/
theorem rainbow33 (S : Config K) (A : Chart K) (xs : List V) (nd : xs.Nodup)
    (onC : ∀ i ∈ xs, A.On (S.pt i)) (len : 33 ≤ xs.length) :
    ∃ zs : List V, zs ⊆ xs ∧ zs.Nodup ∧ zs.length=5 ∧ ¬S.witness zs := by
  obtain ⟨ys,ps,sub,ny,sy,np,sp,_,eq⟩ := representatives S A xs nd onC
  have bound := np.length_le_of_subset sp
  rw [endsLen] at bound
  obtain ⟨zs,inc,n,l,h⟩ := rainbow17 S A ys ny (fun i m => onC i (sub m)) sy (by omega)
  exact ⟨zs,fun _ m => sub (inc m),n,l,h⟩

theorem rainbow36 (S : Config K) (A : Chart K) (xs : List V) (nd : xs.Nodup)
    (onC : ∀ i ∈ xs, A.On (S.pt i)) (len : xs.length=36) :
    ∃ zs : List V, zs ⊆ xs ∧ zs.Nodup ∧ zs.length=5 ∧ ¬S.witness zs :=
  rainbow33 S A xs nd onC (by omega)

theorem curveCap (S : Config K) (bad : S.Counter) (A : Chart K) :
    (sitesOn S A).length ≤ 32 := by
  by_cases h : 33 ≤ (sitesOn S A).length
  · obtain ⟨zs,_,n,l,no⟩ := rainbow33 S A _ ((List.nodup_finRange _).filter _)
      (fun _ m => of_decide_eq_true (List.mem_filter.mp m).2) h
    exact False.elim (no (bad zs n l))
  · omega

theorem antipodal16 (S : Config K) (bad : S.Counter) (A : Chart K)
    (xs : List V) (nd : xs.Nodup) (onC : ∀ i ∈ xs, A.On (S.pt i)) :
    ∃ ps, Paired S A xs ps ∧ xs.length ≤ 16 + ps.length ∧ 2*ps.length ≤ xs.length := by
  obtain ⟨ys,ps,sub,ny,sy,np,sp,opp,len⟩ := representatives S A xs nd onC
  have small : ys.length ≤ 16 := by
    by_cases h : 17 ≤ ys.length
    · obtain ⟨zs,_,n,l,no⟩ := rainbow17 S A ys ny (fun i m => onC i (sub m)) sy h
      exact False.elim (no (bad zs n l))
    · omega
  have cap := np.length_le_of_subset sp
  rw [endsLen] at cap
  exact ⟨ps,⟨np,sp,opp⟩,by omega,cap⟩


theorem cap445 (S : Config K) (root : ∀ z : K, 0 < z → ∃ w, w*w=z)
    (bad : S.Counter) (c e : V) (ne : c ≠ e) :
    sides (link S c e) (others c e) ≤ 445 := by
  by_cases b : 290 ≤ sides (link S c e) (others c e)
  · obtain ⟨A,⟨n,l,u,h⟩,_⟩ := denseChartBound S root (c:=c) (e:=e) ⟨ne,b⟩
    change n+2 ≤ (sitesOn S A).length at u
    have := curveCap S bad A
    have table : ∀ i : Fin 31, 19 ≤ i.val → 300 ≤ 2*i.val*(35-i.val) := by decide
    have low : 300 ≤ 2*n*(35-n) := table ⟨n,by omega⟩ l
    omega
  · omega

theorem atMost16 (S : Config K) (root : ∀ z : K, 0 < z → ∃ w, w*w=z)
    (bad : S.Counter) (xs : List (V × V)) (nd : xs.Nodup)
    (h : ∀ p ∈ xs, p.1 < p.2 ∧ Dense S p.1 p.2) : xs.length ≤ 16 := by
  by_cases empty : xs=[]
  · simp [empty]
  obtain ⟨p,m⟩ := List.exists_mem_of_ne_nil xs empty
  obtain ⟨A,_,g⟩ := commonChart S root (h p m).2
  have sub : ends xs ⊆ sitesOn S A := by
    intro i mi
    obtain ⟨q,mq,eq⟩ := endsMem mi
    obtain ⟨_,u,v⟩ := g _ _ (h q mq).2
    have a : A.On (S.pt i) := by rcases eq with rfl|rfl <;> assumption
    exact List.mem_filter.mpr ⟨List.mem_finRange _,_root_.decide_eq_true a⟩
  have z := (matching S root xs nd h).length_le_of_subset sub
  rw [endsLen] at z
  have := curveCap S bad A
  omega

#print axioms selectNine
#print axioms rainbow17
#print axioms rainbow33
#print axioms rainbow36
#print axioms antipodal16
#print axioms cap445
#print axioms atMost16
end
end Sites827.Rect
namespace Sites827.Rect
open Plane827 HullLoss827 Lean.Grind
noncomputable section
open Classical
set_option maxHeartbeats 900000
variable {K : Type} [Field K]
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem equalProduct {a b c d : K} (l : 1 ≤ a) (h : a < b) (i : b < c)
    (j : c < d) (p : a*d=b*c) : f b+f c < f a+f d := by
  have t := OrderedRing.mul_pos (show 0 < b-a by grind) (show 0 < c-a by grind)
  have m := OrderedRing.mul_pos (show 0 < a by grind) (show 0 < d by grind)
  have one (x y : K) (px : 0 < x) (py : 0 < y) : (f x+f y)*(x*y)=(x+y)*(x*y+1) := by
    unfold f; grind
  have u := one a d (by grind) (by grind)
  have v := one b c (by grind) (by grind)
  rw [← p] at v
  have q : (b-a)*(c-a)=a*(a+d-b-c) := by grind
  rw [q] at t
  have r := OrderedRing.mul_pos_iff.mp t
  have z := OrderedRing.mul_pos (show 0 < a+d-b-c by grind) (show 0 < a*d+1 by grind)
  have eq : (a+d-b-c)*(a*d+1)=(f a+f d-(f b+f c))*(a*d) := by grind
  rw [eq] at z
  have := OrderedRing.mul_pos_iff.mp z
  grind

theorem productLt {a b c d x : K} (l : 1 ≤ a) (h : a < b) (i : b < c)
    (_j : c < d) (px : 1 ≤ x) (u : F a d x ≤ F b c x) : a*d < b*c := by
  let r := b*c/a
  have pa : 0 < a := by grind
  have p : a*r=b*c := by unfold r; grind
  have cr : c < r := by
    have m := OrderedRing.mul_pos (show 0 < b-a by grind) (show 0 < c by grind)
    have q : (b-a)*c=a*(r-c) := by grind
    rw [q] at m
    have := OrderedRing.mul_pos_iff.mp m
    grind
  have z : F b c x < F a r x := by
    have := equalProduct l h i cr p
    unfold F; rw [p]; grind
  have dr : d < r := by
    by_cases v : r < d
    · have := upMid l (show 1 ≤ r by grind) px v; grind
    grind
  have m := OrderedRing.mul_pos pa (show 0 < r-d by grind)
  have eq : a*(r-d)=b*c-a*d := by grind
  rw [eq] at m; grind

theorem increasingGap {r s x y : K} (pr : 0 < r) (rs : r < s) (px : 0 < x) (xy : x < y) :
    f (r*y)-f (s*y) < f (r*x)-f (s*x) := by
  have ps : 0 < s := by grind
  have py : 0 < y := by grind
  have m := OrderedRing.mul_pos (OrderedRing.mul_pos pr ps) (OrderedRing.mul_pos px py)
  have n := OrderedRing.mul_pos (OrderedRing.mul_pos (show 0<s-r by grind)
    (show 0<y-x by grind)) (show 0<r*s*(x*y)+1 by grind)
  have calcF (a b t : K) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
      (f (a*t)-f (b*t))*(a*b*t) = (a-b)*(a*b*t*t-1) := by
    have rt := OrderedRing.mul_pos ha ht
    have st := OrderedRing.mul_pos hb ht
    have er : (1/(a*t))*(a*t)=1 := by grind
    have es : (1/(b*t))*(b*t)=1 := by grind
    unfold f; grind
  have u := calcF r s x pr ps px
  have v := calcF r s y pr ps py
  have eq : (s-r)*(y-x)*(r*s*(x*y)+1) =
      (f (r*x)-f (s*x)-(f (r*y)-f (s*y)))*(r*s*(x*y)) := by grind
  rw [eq] at n
  have := OrderedRing.mul_pos_iff.mp n
  grind

theorem shift {a b c d x y : K} (l : 1 ≤ a) (h : a < b) (i : b < c)
    (j : c < d) (px : 1 ≤ x) (xy : x < y) (u : F a d x ≤ F b c x) :
    F a d y < F b c y := by
  have p := productLt l h i j px u
  have m := increasingGap (OrderedRing.mul_pos (show 0<a by grind) (show 0<d by grind))
    p (show 0<x by grind) xy
  unfold F at u ⊢
  grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem cycleF (x y z : K) : F x y z = F y z x := by rw [flip x y z,back y x z]

/-- If the outside pair is already smaller at b, it stays smaller at f.
Otherwise the first two candidate sets can only fail on the last tie. -/
theorem sevenOrdered {a b c d e f g : K} (l : 1 ≤ a)
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f) (fg : f < g) :
    safe a b c d g ∨ safe a b c e g ∨ safe a c e f g ∨ safe a d e f g := by
  have lb : 1 ≤ b := by grind
  have lc : 1 ≤ c := by grind
  have ld : 1 ≤ d := by grind
  have le : 1 ≤ e := by grind
  have lf : 1 ≤ f := by grind
  have lg : 1 ≤ g := by grind
  have ac : a < c := by grind
  have ce : c < e := by grind
  have eg : e < g := by grind
  have u := upMid l lc lg cd
  by_cases high : F b c e < F a b g
  · have := up lb lc ld de
    have := upFirst l lc ld ab
    have := upFirst l lc le ab
    have := upMid l lb lg bc
    have := upMid l ld lg de
    unfold safe
    grind
  · have h : F a g b ≤ F c e b := by rw [back a g b,← cycleF b c e]; grind
    have w := shift l ac ce eg lb (show b < f by grind) h
    rw [back a g f] at w
    have := upFirst lc le lf cd
    have := up lc le lf fg
    have := up ld le lf fg
    have := upMid l le lg ef
    by_cases q : F a c g = F a e f ∨ F a c g = F c e f
    · have := upFirst l le lf ac
      have m : F a g c ≤ F e f c := by rw [back a g c,← cycleF c e f]; grind
      have v := shift l (show a < e by grind) ef fg lc cd m
      rw [back a g d,← cycleF d e f] at v
      exact .inr (.inr (.inr (by unfold safe; grind)))
    · exact .inr (.inr (.inl (by unfold safe; grind)))

theorem selectSeven (g : V → K) (xs : List V) (nd : xs.Nodup) (len : 7 ≤ xs.length)
    (lo : ∀ i ∈ xs, 1 ≤ g i) (inj : ∀ i ∈ xs, ∀ j ∈ xs, g i = g j → i=j) :
    ∃ a b c d e : V, [a,b,c,d,e] ⊆ xs ∧ [a,b,c,d,e].Nodup ∧
      (values (g a) (g b) (g c) (g d) (g e)).Nodup := by
  let le := fun i j => decide (g i ≤ g j)
  have perm := List.mergeSort_perm xs le
  have pair := List.pairwise_mergeSort (le:=le) (by intro a b c; simp [le];grind)
    (by intro a b; simp [le];grind) xs
  have sorted : (xs.mergeSort le).Pairwise (fun i j => g i < g j) := by
    apply List.Pairwise.imp_of_mem _ (pair.and (perm.nodup_iff.mpr nd))
    intro a b ha hb hh
    have u : g a ≤ g b := of_decide_eq_true hh.1
    have v := inj a (perm.mem_iff.mp ha) b (perm.mem_iff.mp hb)
    have w := hh.2
    grind
  generalize he : xs.mergeSort le = ys at sorted perm
  have size := perm.length_eq
  match ys with
  | [] | [_] | [_,_] | [_,_,_] => simp at size; omega

  | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_] => simp at size; omega
  | a::b::c::d::e::f::z::rest =>
    simp only [List.pairwise_cons] at sorted
    have low := lo a (perm.mem_iff.mp (by simp))
    have ab := sorted.1 b (by simp)
    have bc := sorted.2.1 c (by simp)
    have cd := sorted.2.2.1 d (by simp)
    have de := sorted.2.2.2.1 e (by simp)
    have ef := sorted.2.2.2.2.1 f (by simp)
    have fz := sorted.2.2.2.2.2.1 z (by simp)
    have ac : g a < g c := by grind
    have ad : g a < g d := by grind
    have ce : g c < g e := by grind
    have dz : g d < g z := by grind
    have ez : g e < g z := by grind
    rcases sevenOrdered low ab bc cd de ef fz with h|h|h|h
    · refine ⟨a,b,c,d,z,?_,labelFive g ab bc cd dz,distinct low ab bc cd dz h⟩
      intro i m; apply perm.mem_iff.mp; simp at m ⊢; grind
    · refine ⟨a,b,c,e,z,?_,labelFive g ab bc ce ez,distinct low ab bc ce ez h⟩
      intro i m; apply perm.mem_iff.mp; simp at m ⊢; grind
    · refine ⟨a,c,e,f,z,?_,labelFive g ac ce ef fz,distinct low ac ce ef fz h⟩
      intro i m; apply perm.mem_iff.mp; simp at m ⊢; grind
    · refine ⟨a,d,e,f,z,?_,labelFive g ad de ef fz,distinct low ad de ef fz h⟩
      intro i m; apply perm.mem_iff.mp; simp at m ⊢; grind

theorem selectEight (g : V → K) (xs : List V) (nd : xs.Nodup) (len : 8 ≤ xs.length)
    (lo : ∀ i ∈ xs, 1 ≤ g i) (inj : ∀ i ∈ xs, ∀ j ∈ xs, g i = g j → i=j) :
    ∃ a b c d e : V, [a,b,c,d,e] ⊆ xs ∧ [a,b,c,d,e].Nodup ∧
      (values (g a) (g b) (g c) (g d) (g e)).Nodup := by
  exact selectSeven g xs nd (by omega) lo inj

theorem rainbow13 (S : Config K) (A : Chart K) (xs : List V) (nd : xs.Nodup)
    (onC : ∀ i ∈ xs, A.On (S.pt i)) (uniq : (xs.map (sqParam S A)).Nodup)
    (len : 13 ≤ xs.length) :
    ∃ zs : List V, zs ⊆ xs ∧ zs.Nodup ∧ zs.length=5 ∧ ¬S.witness zs := by
  let x := fun i => A.X (S.pt i)
  let y := fun i => A.Y (S.pt i)
  obtain ⟨ys,sub,ny,ly,side⟩ := half xs nd (fun i => 1 ≤ x i ^ 2)
  have size : 7 ≤ ys.length := by omega
  have inv (i : V) (m : i ∈ ys) : x i * y i = 1 := onC i (sub m)
  have inj (i : V) (m : i ∈ ys) (j : V) (n : j ∈ ys) (u : x i ^ 2 = x j ^ 2) : i=j :=
    mapUniq _ _ uniq (sub m) (sub n) u
  rcases side with lo|hi
  · obtain ⟨a,b,c,d,e,t,n,h⟩ := selectSeven (fun i => x i ^ 2) ys ny size lo inj
    exact ⟨_,fun _ m => sub (t m),n,rfl,rainbowWithin S A.sim (fun i m => inv i (t m)) h⟩
  · have iy (i : V) (m : i ∈ ys) (j : V) (n : j ∈ ys) (u : y i ^ 2 = y j ^ 2) : i=j := by
      apply inj i m j n
      have := inv i m; have := inv j n; grind
    obtain ⟨a,b,c,d,e,t,n,h⟩ := selectSeven (fun i => y i ^ 2) ys ny size
      (fun i m => dual _ _ (inv i m) (hi i m)) iy
    let U := fun p => (A.Y p,A.X p)
    have su : Similar U (A.u^2+A.v^2) := by
      refine ⟨A.nz,fun p q => ?_⟩
      rw [← A.sim.2]; simp only [U,Chart.coord,Plane827.d]; grind
    refine ⟨_,fun _ m => sub (t m),n,rfl,rainbowWithin S su ?_ h⟩
    intro i m
    change y i * x i=1
    have := inv i (t m); grind

/-- The selected five sites lie in xs, regardless of any sites outside it. -/
theorem rainbow25 (S : Config K) (A : Chart K) (xs : List V) (nd : xs.Nodup)
    (onC : ∀ i ∈ xs, A.On (S.pt i)) (len : 25 ≤ xs.length) :
    ∃ zs : List V, zs ⊆ xs ∧ zs.Nodup ∧ zs.length=5 ∧ ¬S.witness zs := by
  obtain ⟨ys,ps,sub,ny,sy,np,sp,_,eq⟩ := representatives S A xs nd onC
  have bound := np.length_le_of_subset sp
  rw [endsLen] at bound
  obtain ⟨zs,inc,n,l,h⟩ := rainbow13 S A ys ny (fun i m => onC i (sub m)) sy (by omega)
  exact ⟨zs,fun _ m => sub (inc m),n,l,h⟩

theorem curveCap24 (S : Config K) (bad : S.Counter) (A : Chart K) :
    (sitesOn S A).length ≤ 24 := by
  by_cases h : 25 ≤ (sitesOn S A).length
  · obtain ⟨zs,_,n,l,no⟩ := rainbow25 S A _ ((List.nodup_finRange _).filter _)
      (fun _ m => of_decide_eq_true (List.mem_filter.mp m).2) h
    exact False.elim (no (bad zs n l))
  · omega

theorem antipodal12 (S : Config K) (bad : S.Counter) (A : Chart K)
    (xs : List V) (nd : xs.Nodup) (onC : ∀ i ∈ xs, A.On (S.pt i)) :
    ∃ ps, Paired S A xs ps ∧ xs.length ≤ 12 + ps.length ∧ 2*ps.length ≤ xs.length := by
  obtain ⟨ys,ps,sub,ny,sy,np,sp,opp,len⟩ := representatives S A xs nd onC
  have small : ys.length ≤ 12 := by
    by_cases h : 13 ≤ ys.length
    · obtain ⟨zs,_,n,l,no⟩ := rainbow13 S A ys ny (fun i m => onC i (sub m)) sy h
      exact False.elim (no (bad zs n l))
    · omega
  have cap := np.length_le_of_subset sp
  rw [endsLen] at cap
  exact ⟨ps,⟨np,sp,opp⟩,by omega,cap⟩


theorem cap319 (S : Config K) (root : ∀ z : K, 0 < z → ∃ w, w*w=z)
    (bad : S.Counter) (c e : V) (ne : c ≠ e) :
    sides (link S c e) (others c e) ≤ 319 := by
  by_cases b : 290 ≤ sides (link S c e) (others c e)
  · obtain ⟨A,⟨n,l,u,h⟩,_⟩ := denseChartBound S root (c:=c) (e:=e) ⟨ne,b⟩
    change n+2 ≤ (sitesOn S A).length at u
    have := curveCap24 S bad A
    have table : ∀ i : Fin 23, 19 ≤ i.val → 552 ≤ 2*i.val*(35-i.val) := by decide
    have low : 552 ≤ 2*n*(35-n) := table ⟨n,by omega⟩ l
    omega
  · omega

theorem atMost12 (S : Config K) (root : ∀ z : K, 0 < z → ∃ w, w*w=z)
    (bad : S.Counter) (xs : List (V × V)) (nd : xs.Nodup)
    (h : ∀ p ∈ xs, p.1 < p.2 ∧ Dense S p.1 p.2) : xs.length ≤ 12 := by
  by_cases empty : xs=[]
  · simp [empty]
  obtain ⟨p,m⟩ := List.exists_mem_of_ne_nil xs empty
  obtain ⟨A,_,g⟩ := commonChart S root (h p m).2
  have sub : ends xs ⊆ sitesOn S A := by
    intro i mi
    obtain ⟨q,mq,eq⟩ := endsMem mi
    obtain ⟨_,u,v⟩ := g _ _ (h q mq).2
    have a : A.On (S.pt i) := by rcases eq with rfl|rfl <;> assumption
    exact List.mem_filter.mpr ⟨List.mem_finRange _,_root_.decide_eq_true a⟩
  have z := (matching S root xs nd h).length_le_of_subset sub
  rw [endsLen] at z
  have := curveCap24 S bad A
  omega

/-- A dense pair forces at least nine antipodal pairs on its common curve.
Each of these nine has at least 171 sides, possibly fewer than 290. -/
theorem denseForcesNine (S : Config K) (bad : S.Counter)
    (root : ∀ z : K, 0 < z → ∃ w, w*w=z) {c e : V} (dense : Dense S c e) :
    ∃ A : Chart K, Large S A ∧ A.Opp (S.pt c) (S.pt e) ∧
      ∃ ps, Paired S A (sitesOn S A) ps ∧ 9 ≤ ps.length ∧
        ∀ p ∈ ps, 171 ≤ sides (link S p.1 p.2) (others p.1 p.2) := by
  obtain ⟨A,a,o,_⟩ := denseChart S root dense
  have n : (sitesOn S A).Nodup := (List.nodup_finRange _).filter _
  have onC (i : V) (m : i ∈ sitesOn S A) : A.On (S.pt i) :=
    of_decide_eq_true (List.mem_filter.mp m).2
  obtain ⟨ps,h,l,_⟩ := antipodal12 S bad A _ n onC
  change 21 ≤ (sitesOn S A).length at a
  refine ⟨A,a,o,ps,h,by omega,fun p m => ?_⟩
  have b := pairedSides S A _ n onC h p m
  have := Nat.le_trans (Nat.mul_le_mul (show 19 ≤ (sitesOn S A).length-2 by omega)
    (show 18 ≤ (sitesOn S A).length-3 by omega)) b
  omega

#print axioms shift
#print axioms sevenOrdered
#print axioms selectSeven
#print axioms selectEight
#print axioms rainbow13
#print axioms rainbow25
#print axioms curveCap24
#print axioms antipodal12
#print axioms cap319
#print axioms atMost12
#print axioms denseForcesNine
end
end Sites827.Rect
namespace Sites827.Rect.Six
open Lean.Grind
set_option maxHeartbeats 6000000
variable {M : Type} [IntModule M] [LE M] [LT M] [Std.IsLinearOrder M] [Std.LawfulOrderLT M] [OrderedAdd M]
theorem impossible {aa ab ac ad ae af bb bc bd be bf cc cd ce cf dd de df ee ef ff : M}
    (ma : aa < ab)
    (daa : ab + ab < aa + bb)
    (dab : ac + bb < ab + bc)
    (dac : ad + bc < ac + bd)
    (dad : ae + bd < ad + be)
    (dae : af + be < ae + bf)
    (mb : ab < ac)
    (dbb : bc + bc < bb + cc)
    (dbc : bd + cc < bc + cd)
    (dbd : be + cd < bd + ce)
    (dbe : bf + ce < be + cf)
    (mc : ac < ad)
    (dcc : cd + cd < cc + dd)
    (dcd : ce + dd < cd + de)
    (dce : cf + de < ce + df)
    (md : ad < ae)
    (ddd : de + de < dd + ee)
    (dde : df + ee < de + ef)
    (me : ae < af)
    (_dee : ef + ef < ee + ff)
    (ubc : bb + cc + ab + ab < bc + bc + ac + ac)
    (uad : aa + dd + aa + aa < ad + ad + ad + ad)
    (uac : aa + cc + aa + aa < ac + ac + ac + ac)
    (h0 : ((ab + ae + be) = (ac + ad + cd) ∧ (bb + be + be) < (bc + bd + cd) ∧ (bc + be + ce) < (cc + cd + cd) ∧ (bd + be + de) < (cd + cd + dd) ∧ (be + be + ee) < (cd + ce + de) ∧ (be + bf + ef) < (cd + cf + df)) ∨
      ((ab + ae + be) = (bc + bd + cd) ∧ (ac + ad + cd) < (aa + ae + ae) ∧ (ac + ae + ce) < (cc + cd + cd) ∧ (ad + ae + de) < (cd + cd + dd) ∧ (ae + ae + ee) < (cd + ce + de) ∧ (ae + af + ef) < (cd + cf + df)) ∨
      ((ac + ae + ce) = (bc + bd + cd) ∧ (ab + ad + bd) < (aa + ae + ae) ∧ (bb + bd + bd) < (ab + ae + be) ∧ (ad + ae + de) < (bd + bd + dd) ∧ (ae + ae + ee) < (bd + be + de) ∧ (ae + af + ef) < (bd + bf + df)) ∨
      ((ad + ae + de) = (bc + bd + cd) ∧ (ab + ac + bc) < (aa + ae + ae) ∧ (bb + bc + bc) < (ab + ae + be) ∧ (bc + bc + cc) < (ac + ae + ce) ∧ (ae + ae + ee) < (bc + be + ce) ∧ (ae + af + ef) < (bc + bf + cf)) ∨
      ((ad + ae + de) = (bc + be + ce) ∧ (ab + ac + bc) < (aa + ad + ad) ∧ (bb + bc + bc) < (ab + ad + bd) ∧ (bc + bc + cc) < (ac + ad + cd) ∧ (bc + bd + cd) < (ad + ad + dd) ∧ (ad + af + df) < (bc + bf + cf)))
    (h1 : ((ab + af + bf) = (ac + ad + cd) ∧ (bb + bf + bf) < (bc + bd + cd) ∧ (bc + bf + cf) < (cc + cd + cd) ∧ (bd + bf + df) < (cd + cd + dd) ∧ (be + bf + ef) < (cd + ce + de) ∧ (bf + bf + ff) < (cd + cf + df)) ∨
      ((ab + af + bf) = (bc + bd + cd) ∧ (ac + ad + cd) < (aa + af + af) ∧ (ac + af + cf) < (cc + cd + cd) ∧ (ad + af + df) < (cd + cd + dd) ∧ (ae + af + ef) < (cd + ce + de) ∧ (af + af + ff) < (cd + cf + df)) ∨
      ((ac + af + cf) = (bc + bd + cd) ∧ (ab + ad + bd) < (aa + af + af) ∧ (bb + bd + bd) < (ab + af + bf) ∧ (ad + af + df) < (bd + bd + dd) ∧ (ae + af + ef) < (bd + be + de) ∧ (af + af + ff) < (bd + bf + df)) ∨
      ((ad + af + df) = (bc + bd + cd) ∧ (ab + ac + bc) < (aa + af + af) ∧ (bb + bc + bc) < (ab + af + bf) ∧ (bc + bc + cc) < (ac + af + cf) ∧ (ae + af + ef) < (bc + be + ce) ∧ (af + af + ff) < (bc + bf + cf)) ∨
      ((ad + af + df) = (bc + bf + cf) ∧ (ab + ac + bc) < (aa + ad + ad) ∧ (bb + bc + bc) < (ab + ad + bd) ∧ (bc + bc + cc) < (ac + ad + cd) ∧ (bc + bd + cd) < (ad + ad + dd) ∧ (bc + be + ce) < (ad + ae + de)))
    (h2 : ((ab + af + bf) = (ac + ae + ce) ∧ (bb + bf + bf) < (bc + be + ce) ∧ (bc + bf + cf) < (cc + ce + ce) ∧ (bd + bf + df) < (cd + ce + de) ∧ (be + bf + ef) < (ce + ce + ee) ∧ (bf + bf + ff) < (ce + cf + ef)) ∨
      ((ab + af + bf) = (bc + be + ce) ∧ (ac + ae + ce) < (aa + af + af) ∧ (ac + af + cf) < (cc + ce + ce) ∧ (ad + af + df) < (cd + ce + de) ∧ (ae + af + ef) < (ce + ce + ee) ∧ (af + af + ff) < (ce + cf + ef)) ∨
      ((ac + af + cf) = (bc + be + ce) ∧ (ab + ae + be) < (aa + af + af) ∧ (bb + be + be) < (ab + af + bf) ∧ (ad + af + df) < (bd + be + de) ∧ (ae + af + ef) < (be + be + ee) ∧ (af + af + ff) < (be + bf + ef)) ∨
      ((ae + af + ef) = (bc + be + ce) ∧ (ab + ac + bc) < (aa + af + af) ∧ (bb + bc + bc) < (ab + af + bf) ∧ (bc + bc + cc) < (ac + af + cf) ∧ (bc + bd + cd) < (ad + af + df) ∧ (af + af + ff) < (bc + bf + cf)) ∨
      ((ae + af + ef) = (bc + bf + cf) ∧ (ab + ac + bc) < (aa + ae + ae) ∧ (bb + bc + bc) < (ab + ae + be) ∧ (bc + bc + cc) < (ac + ae + ce) ∧ (bc + bd + cd) < (ad + ae + de) ∧ (bc + be + ce) < (ae + ae + ee)))
    (h3 : ((ab + af + bf) = (ad + ae + de) ∧ (bb + bf + bf) < (bd + be + de) ∧ (bc + bf + cf) < (cd + ce + de) ∧ (bd + bf + df) < (dd + de + de) ∧ (be + bf + ef) < (de + de + ee) ∧ (bf + bf + ff) < (de + df + ef)) ∨
      ((ab + af + bf) = (bd + be + de) ∧ (ad + ae + de) < (aa + af + af) ∧ (ac + af + cf) < (cd + ce + de) ∧ (ad + af + df) < (dd + de + de) ∧ (ae + af + ef) < (de + de + ee) ∧ (af + af + ff) < (de + df + ef)) ∨
      ((ad + af + df) = (bd + be + de) ∧ (ab + ae + be) < (aa + af + af) ∧ (bb + be + be) < (ab + af + bf) ∧ (bc + be + ce) < (ac + af + cf) ∧ (ae + af + ef) < (be + be + ee) ∧ (af + af + ff) < (be + bf + ef)) ∨
      ((ae + af + ef) = (bd + be + de) ∧ (ab + ad + bd) < (aa + af + af) ∧ (bb + bd + bd) < (ab + af + bf) ∧ (bc + bd + cd) < (ac + af + cf) ∧ (bd + bd + dd) < (ad + af + df) ∧ (af + af + ff) < (bd + bf + df)) ∨
      ((ae + af + ef) = (bd + bf + df) ∧ (ab + ad + bd) < (aa + ae + ae) ∧ (bb + bd + bd) < (ab + ae + be) ∧ (bc + bd + cd) < (ac + ae + ce) ∧ (bd + bd + dd) < (ad + ae + de) ∧ (bd + be + de) < (ae + ae + ee)))
    (h4 : ((ac + af + cf) = (ad + ae + de) ∧ (bc + bf + cf) < (bd + be + de) ∧ (cc + cf + cf) < (cd + ce + de) ∧ (cd + cf + df) < (dd + de + de) ∧ (ce + cf + ef) < (de + de + ee) ∧ (cf + cf + ff) < (de + df + ef)) ∨
      ((ac + af + cf) = (cd + ce + de) ∧ (ad + ae + de) < (aa + af + af) ∧ (bd + be + de) < (ab + af + bf) ∧ (ad + af + df) < (dd + de + de) ∧ (ae + af + ef) < (de + de + ee) ∧ (af + af + ff) < (de + df + ef)) ∨
      ((ad + af + df) = (cd + ce + de) ∧ (ac + ae + ce) < (aa + af + af) ∧ (bc + be + ce) < (ab + af + bf) ∧ (cc + ce + ce) < (ac + af + cf) ∧ (ae + af + ef) < (ce + ce + ee) ∧ (af + af + ff) < (ce + cf + ef)) ∨
      ((ae + af + ef) = (cd + ce + de) ∧ (ac + ad + cd) < (aa + af + af) ∧ (bc + bd + cd) < (ab + af + bf) ∧ (cc + cd + cd) < (ac + af + cf) ∧ (cd + cd + dd) < (ad + af + df) ∧ (af + af + ff) < (cd + cf + df)) ∨
      ((ae + af + ef) = (cd + cf + df) ∧ (ac + ad + cd) < (aa + ae + ae) ∧ (bc + bd + cd) < (ab + ae + be) ∧ (cc + cd + cd) < (ac + ae + ce) ∧ (cd + cd + dd) < (ad + ae + de) ∧ (cd + ce + de) < (ae + ae + ee)))
    (h5 : ((bc + bf + cf) = (bd + be + de) ∧ (ad + ae + de) < (ac + af + cf) ∧ (cc + cf + cf) < (cd + ce + de) ∧ (cd + cf + df) < (dd + de + de) ∧ (ce + cf + ef) < (de + de + ee) ∧ (cf + cf + ff) < (de + df + ef)) ∨
      ((bc + bf + cf) = (cd + ce + de) ∧ (ad + ae + de) < (ab + af + bf) ∧ (bd + be + de) < (bb + bf + bf) ∧ (bd + bf + df) < (dd + de + de) ∧ (be + bf + ef) < (de + de + ee) ∧ (bf + bf + ff) < (de + df + ef)) ∨
      ((bd + bf + df) = (cd + ce + de) ∧ (ac + ae + ce) < (ab + af + bf) ∧ (bc + be + ce) < (bb + bf + bf) ∧ (cc + ce + ce) < (bc + bf + cf) ∧ (be + bf + ef) < (ce + ce + ee) ∧ (bf + bf + ff) < (ce + cf + ef)) ∨
      ((be + bf + ef) = (cd + ce + de) ∧ (ac + ad + cd) < (ab + af + bf) ∧ (bc + bd + cd) < (bb + bf + bf) ∧ (cc + cd + cd) < (bc + bf + cf) ∧ (cd + cd + dd) < (bd + bf + df) ∧ (bf + bf + ff) < (cd + cf + df)) ∨
      ((be + bf + ef) = (cd + cf + df) ∧ (ac + ad + cd) < (ab + ae + be) ∧ (bc + bd + cd) < (bb + be + be) ∧ (cc + cd + cd) < (bc + be + ce) ∧ (cd + cd + dd) < (bd + be + de) ∧ (cd + ce + de) < (be + be + ee)))
    : False := by
  grind (splits := 10000)
end Sites827.Rect.Six
namespace Sites827.Rect.Six
open Lean.Grind
noncomputable section
set_option maxHeartbeats 800000
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

/-- Positive scalars in additive notation. No logarithm or completeness is needed. -/
structure Weight (K : Type) [LT K] [OfNat K 0] where
  val : K
  pos : 0 < val

namespace Weight
omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem ext {x y : Weight K} (h : x.val=y.val) : x=y := by cases x; cases y; grind
theorem nz (x : Weight K) : x.val ≠ 0 := by have := x.pos; grind
theorem posInv {a : K} (p : 0<a) : 0<a⁻¹ := by
  have m := Field.inv_mul_cancel (show a ≠ 0 by grind)
  have := OrderedRing.mul_pos_iff.mp (show 0<a⁻¹*a by rw [m]; grind)
  grind
theorem posPow {a : K} (p : 0<a) (n : Nat) : 0<a^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; grind
  | succ n ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_pos ih p
theorem posZ {a : K} (p : 0<a) (n : Int) : 0<a^n := by
  cases n with
  | ofNat n => change 0 < a ^ (n : Int); rw [Field.zpow_natCast]; exact posPow p n
  | negSucc n =>
    change 0 < a ^ (-((n+1 : Nat) : Int))
    rw [Field.zpow_neg,Field.zpow_natCast]
    exact posInv (posPow p _)

instance : Zero (Weight K) := ⟨⟨1,by grind⟩⟩
instance : Add (Weight K) := ⟨fun x y => ⟨x.val*y.val,OrderedRing.mul_pos x.pos y.pos⟩⟩
instance : Neg (Weight K) := ⟨fun x => ⟨x.val⁻¹,posInv x.pos⟩⟩
instance : Sub (Weight K) := ⟨fun x y => x + -y⟩
instance : SMul Nat (Weight K) := ⟨fun n x => ⟨x.val^n,posPow x.pos n⟩⟩
instance : SMul Int (Weight K) := ⟨fun n x => ⟨x.val^n,posZ x.pos n⟩⟩
instance : IntModule (Weight K) where
  add_zero x := ext (show x.val*1=x.val by grind)
  add_comm x y := ext (show x.val*y.val=y.val*x.val by grind)
  add_assoc x y z := ext (show x.val*y.val*z.val=x.val*(y.val*z.val) by grind)
  neg_add_cancel x := ext (Field.inv_mul_cancel x.nz)
  sub_eq_add_neg _ _ := rfl
  zero_zsmul x := ext (Field.zpow_zero x.val)
  one_zsmul x := ext (Field.zpow_one x.val)
  add_zsmul n m x := ext (Field.zpow_add x.nz n m)
  zsmul_natCast_eq_nsmul n x := ext (Field.zpow_natCast x.val n)

instance : LE (Weight K) := ⟨fun x y => x.val ≤ y.val⟩
instance : LT (Weight K) := ⟨fun x y => x.val < y.val⟩
instance : Std.IsLinearOrder (Weight K) where
  le_refl x := show x.val ≤ x.val by grind
  le_trans x y z := show x.val ≤ y.val → y.val ≤ z.val → x.val ≤ z.val by grind
  le_antisymm x y := fun (h : x.val ≤ y.val) (j : y.val ≤ x.val) => ext (by grind)
  le_total x y := show x.val ≤ y.val ∨ y.val ≤ x.val by grind
instance : Std.LawfulOrderLT (Weight K) where
  lt_iff x y := show x.val < y.val ↔ x.val ≤ y.val ∧ ¬ y.val ≤ x.val by grind
instance : OrderedAdd (Weight K) where
  add_le_left_iff {x y} z := by
    change x.val ≤ y.val ↔ x.val*z.val ≤ y.val*z.val
    have := OrderedRing.mul_lt_mul_of_pos_right (c:=z.val) (a:=x.val) (b:=y.val)
    have := OrderedRing.mul_lt_mul_of_pos_right (c:=z.val) (a:=y.val) (b:=x.val)
    have := z.pos; grind
end Weight

open Classical
theorem pos1 {x : K} (h : 1 ≤ x) : 0<x := by grind
theorem posPlus {x : K} (h : 0 < x) : 0 < 1+x := by grind
theorem cmp {x y z : K} (hz : 0<z) (h : x*z < y*z) : x < y := by
  have := OrderedRing.mul_lt_mul_of_pos_right (a:=y) (b:=x) (c:=z)
  grind
theorem squareLT {x y : K} (p : 0<x) (h : x<y) : x^2<y^2 := by
  have m := OrderedRing.mul_pos (show 0<y-x by grind) (show 0<y+x by grind)
  have e : (y-x)*(y+x)=y^2-x^2 := by grind
  rw [e] at m; grind

def raw (z : K) : Weight K :=
  if h : 0<z then
    ⟨(1+z)^2*(z)⁻¹,OrderedRing.mul_pos (Weight.posPow (posPlus h) _) (Weight.posInv h)⟩
  else 0

def W (x y : K) := raw (x*y)
theorem ws (x y : K) : W x y=W y x := by
  unfold W; rw [show x*y=y*x by grind]

theorem wid {x y : K} (p : 0<x) (q : 0<y) :
    (W x y).val*(x*y)=(1+x*y)^2 := by
  have h := OrderedRing.mul_pos p q
  rw [W,raw,dif_pos h]
  change (1+x*y)^2*(x*y)⁻¹*(x*y)=_
  rw [Semiring.mul_assoc,Field.inv_mul_cancel (by grind)]; grind

theorem wm {a x y : K} (l : 1 ≤ a) (h : 1 ≤ x) (j : x < y) : W a x < W a y := by
  have pa := pos1 l
  have px := pos1 h
  have py : 0 < y := by grind
  have t := OrderedRing.mul_nonneg (show 0 ≤ a-1 by grind) (show 0 ≤ x by grind)
  have t' : (a-1)*x=a*x-x := by grind
  rw [t'] at t
  have m := grow (show 1 ≤ a*x by grind) (OrderedRing.mul_lt_mul_of_pos_left j pa)
  have eq (z : K) (p : 0<z) : (W a z).val = f (a*z)+2 := by
    have := wid pa p
    have := OrderedRing.mul_pos pa p
    unfold f; grind
  change (W a x).val < (W a y).val
  rw [eq x px,eq y py]; grind

theorem wd {a b x y : K} (l : 1 ≤ a) (m : 1 ≤ x) (h : a < b) (j : x < y) :
    W a y + W b x < W a x + W b y := by
  have pa := pos1 l
  have px := pos1 m
  have pb : 0<b := by grind
  have py : 0<y := by grind
  have p := OrderedRing.mul_pos (show 0 < b-a by grind) (show 0 < y-x by grind)
  have eq : (b-a)*(y-x)=(1+a*x)*(1+b*y)-(1+a*y)*(1+b*x) := by grind
  rw [eq] at p
  have u := squareLT (OrderedRing.mul_pos (posPlus (OrderedRing.mul_pos pa py))
    (posPlus (OrderedRing.mul_pos pb px))) (show (1+a*y)*(1+b*x)<(1+a*x)*(1+b*y) by grind)
  change (W a y).val*(W b x).val < (W a x).val*(W b y).val
  apply cmp (OrderedRing.mul_pos (OrderedRing.mul_pos pa py) (OrderedRing.mul_pos pb px))
  have eq1 : (W a y).val*(W b x).val*(a*y*(b*x))=((1+a*y)*(1+b*x))^2 := by
    have := wid pa py; have := wid pb px; grind
  have eq2 : (W a x).val*(W b y).val*(a*y*(b*x))=((1+a*x)*(1+b*y))^2 := by
    have := wid pa px; have := wid pb py; grind
  rw [eq1,eq2]; exact u

theorem wu {a i j : K} (ha : 1 ≤ a) (hi : 1 ≤ i) (h : i < j) :
    W i i + W j j + W a i + W a i < W i j + W i j + W a j + W a j := by
  have pa := pos1 ha
  have pi := pos1 hi
  have pj : 0<j := by grind
  have pij := OrderedRing.mul_pos pi pj
  have p := OrderedRing.mul_nonneg (show 0 ≤ a-1 by grind) (show 0 ≤ i by grind)
  have e : (a-1)*i=a*i-i := by grind
  rw [e] at p
  have m := OrderedRing.mul_nonneg (show 0 ≤ j-i by grind) (show 0 ≤ a*i-1 by grind)
  have n : (j-i)*(a*i-1)=2*i*(1+a*j)-(i+j)*(1+a*i) := by grind
  rw [n] at m
  have p1 := OrderedRing.mul_pos (show 0<i+j by grind) (posPlus (OrderedRing.mul_pos pa pi))
  have s : ((i+j)*(1+a*i))^2 ≤ (2*i*(1+a*j))^2 := by
    by_cases v : (i+j)*(1+a*i)<2*i*(1+a*j)
    · have := squareLT p1 v; grind
    have eq : (i+j)*(1+a*i)=2*i*(1+a*j) := by grind
    rw [eq]; grind
  have p4 : 0 < 4*i*j := OrderedRing.mul_pos (OrderedRing.mul_pos (by grind) pi) pj
  have scale : (i+j)^2*(W a i).val ≤ 4*i*j*(W a j).val := by
    have u : (i+j)^2*(W a i).val*(a*i) = ((i+j)*(1+a*i))^2 := by have := wid pa pi; grind
    have v : 4*i*j*(W a j).val*(a*i) = (2*i*(1+a*j))^2 := by have := wid pa pj; grind
    rw [← u,← v] at s
    have := OrderedRing.mul_lt_mul_of_pos_right (a:=4*i*j*(W a j).val)
      (b:=(i+j)^2*(W a i).val)  (c:=a*i)
    have := OrderedRing.mul_pos pa pi
    grind
  let X := (1+i*i)*(1+j*j)
  let Y := (1+i*j)^2
  have posX : 0<X := OrderedRing.mul_pos (posPlus (OrderedRing.mul_pos pi pi))
    (posPlus (OrderedRing.mul_pos pj pj))
  have posY : 0<Y := Weight.posPow (posPlus pij) 2
  have z : 4*i*j*X < Y*(i+j)^2 := by
    have t := OrderedRing.mul_lt_mul_of_pos_left h pi
    have q := OrderedRing.mul_nonneg (show 0 ≤ i-1 by grind) (show 0 ≤ i by grind)
    rw [show (i-1)*i=i*i-i by grind] at q
    have z := Weight.posPow (OrderedRing.mul_pos (show 0<i*j-1 by grind) (show 0<j-i by grind)) 2
    have id : ((i*j-1)*(j-i))^2=Y*(i+j)^2-4*i*j*X := by unfold X Y; grind
    rw [id] at z; grind
  have main : X*(W a i).val < Y*(W a j).val := by
    have u := OrderedRing.mul_lt_mul_of_pos_right z (W a i).pos
    have v := OrderedRing.mul_nonneg (show 0 ≤ Y by grind)
      (show 0 ≤ 4*i*j*(W a j).val-(i+j)^2*(W a i).val by grind)
    apply cmp p4
    rw [show Y*(4*i*j*(W a j).val-(i+j)^2*(W a i).val)=Y*(W a j).val*(4*i*j)-Y*(i+j)^2*(W a i).val by grind] at v
    rw [show X*(W a i).val*(4*i*j)=4*i*j*X*(W a i).val by grind]
    grind
  have sq := squareLT (OrderedRing.mul_pos posX (W a i).pos) main
  change (W i i).val*(W j j).val*(W a i).val*(W a i).val <
    (W i j).val*(W i j).val*(W a j).val*(W a j).val
  apply cmp (Weight.posPow pij 2)
  have sx : (W i i).val*(W j j).val*(W a i).val*(W a i).val*(i*j)^2=(X*(W a i).val)^2 := by
    have := wid pi pi; have := wid pj pj; unfold X; grind
  have sy : (W i j).val*(W i j).val*(W a j).val*(W a j).val*(i*j)^2=(Y*(W a j).val)^2 := by
    have := wid pi pj; unfold Y; grind
  rw [sx,sy]; exact sq

def T (a b c : K) := W a b + W a c + W b c

theorem triId {a b c : K} (pa : 0 < a) (pb : 0 < b) (pc : 0 < c) :
    (T a b c).val = (F a b c)^2 ∧ 0 < F a b c := by
  have ab := OrderedRing.mul_pos pa pb
  have ac := OrderedRing.mul_pos pa pc
  have bc := OrderedRing.mul_pos pb pc
  have abc := OrderedRing.mul_pos ab pc
  have f1 : F a b c * (a*b*c) = (1+a*b)*(1+a*c)*(1+b*c) := by
    have := show (1/a)*a=1 by grind
    have := show (1/b)*b=1 by grind
    have := show (1/c)*c=1 by grind
    have := show (1/(a*b*c))*(a*b*c)=1 by grind
    unfold F f; grind
  have p := OrderedRing.mul_pos (OrderedRing.mul_pos (posPlus ab) (posPlus ac)) (posPlus bc)
  rw [← f1] at p
  have pF := OrderedRing.mul_pos_iff.mp p
  refine ⟨?_,by grind⟩
  have z : (T a b c).val * (a*b*c)^2 = ((1+a*b)*(1+a*c)*(1+b*c))^2 := by
    change (W a b).val*(W a c).val*(W b c).val*(a*b*c)^2=_
    rw [show (W a b).val*(W a c).val*(W b c).val*(a*b*c)^2=
      (W a b).val*(a*b)*((W a c).val*(a*c))*((W b c).val*(b*c)) by grind,
      wid pa pb,wid pa pc,wid pb pc]
    grind
  rw [← f1] at z
  have cancel (x y z : K) (nz : 0 < z) (m : x*z^2=(y*z)^2) : x=y^2 := by
    have n : z ≠ 0 := by grind
    have q : (x-y^2)*z^2=0 := by grind
    grind
  exact cancel _ _ _ abc z

theorem tieEq {a b c d x y : K} (pa : 1 ≤ a) (pb : 1 ≤ b) (pc : 1 ≤ c)
    (pd : 1 ≤ d) (px : 1 ≤ x) (py : 1 ≤ y) (h : F a b x = F c d y) :
    T a b x = T c d y := by
  apply Weight.ext
  rw [(triId (pos1 pa) (pos1 pb) (pos1 px)).1,(triId (pos1 pc) (pos1 pd) (pos1 py)).1,h]

theorem tieShift {a b c d x : K} (l : 1 ≤ a) (h : a < b) (i : b < c)
    (j : c < d) (px : 1 ≤ x) (u : T a d x = T b c x) :
    (∀ y : K, 1 ≤ y → y < x → T b c y < T a d y) ∧
    (∀ y : K, x < y → T a d y < T b c y) := by
  have eq (z : K) (pz : 1 ≤ z) : T a d z < T b c z ↔ F a d z < F b c z := by
    obtain ⟨p,q⟩ := triId (pos1 l) (show 0<d by grind) (pos1 pz)
    obtain ⟨r,s⟩ := triId (show 0<b by grind) (show 0<c by grind) (pos1 pz)
    change (T a d z).val < (T b c z).val ↔ _
    rw [p,r]
    constructor
    · intro lt
      by_cases v : F b c z < F a d z
      · have := squareLT s v; grind
      grind
    · exact squareLT q
  have nu : ¬F a d x < F b c x := by rw [← eq x px,u]; grind
  have r : F a d x ≤ F b c x := by
    obtain ⟨p,q⟩ := triId (pos1 l) (show 0<d by grind) (pos1 px)
    obtain ⟨r,s⟩ := triId (show 0<b by grind) (show 0<c by grind) (pos1 px)
    rw [u,r] at p
    by_cases v : F b c x < F a d x
    · have := squareLT s v; grind
    grind
  constructor
  · intro y py yx
    have v : F b c y < F a d y := by
      by_cases w : F a d y ≤ F b c y
      · exact False.elim (nu (shift l h i j py yx w))
      grind
    obtain ⟨p,_⟩ := triId (pos1 l) (show 0<d by grind) (pos1 py)
    obtain ⟨r,s⟩ := triId (show 0<b by grind) (show 0<c by grind) (pos1 py)
    change (T b c y).val < (T a d y).val
    rw [p,r]; exact squareLT s v
  · intro y xy
    exact (eq y (by grind)).mpr (shift l h i j px xy r)
end
end Sites827.Rect.Six
namespace Sites827.Rect.Six
open Lean.Grind
noncomputable section
set_option maxHeartbeats 3200000
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem midT (x y z : K) : T x z y = T x y z := by
  unfold T; rw [ws z y]; grind

theorem frontT (x y z : K) : T y z x = T x y z := by
  unfold T; rw [ws y x,ws z x]; grind

theorem block0 {a b c d e f : K} (ha : 1 ≤ a)
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f)
    (h : ¬ safe a b c d e) :
    (T a b e = T a c d ∧ T b b e < T b c d ∧ T b c e < T c c d ∧ T b d e < T c d d ∧ T b e e < T c d e ∧ T b e f < T c d f) ∨
    (T a b e = T b c d ∧ T a c d < T a a e ∧ T a c e < T c c d ∧ T a d e < T c d d ∧ T a e e < T c d e ∧ T a e f < T c d f) ∨
    (T a c e = T b c d ∧ T a b d < T a a e ∧ T b b d < T a b e ∧ T a d e < T b d d ∧ T a e e < T b d e ∧ T a e f < T b d f) ∨
    (T a d e = T b c d ∧ T a b c < T a a e ∧ T b b c < T a b e ∧ T b c c < T a c e ∧ T a e e < T b c e ∧ T a e f < T b c f) ∨
    (T a d e = T b c e ∧ T a b c < T a a d ∧ T b b c < T a b d ∧ T b c c < T a c d ∧ T b c d < T a d d ∧ T a d f < T b c f) := by
  have hb : 1 ≤ b := by grind
  have hc : 1 ≤ c := by grind
  have hd : 1 ≤ d := by grind
  have he : 1 ≤ e := by grind
  have hf : 1 ≤ f := by grind
  have cases : F a b e = F a c d ∨ F a b e = F b c d ∨ F a c e = F b c d ∨ F a d e = F b c d ∨ F a d e = F b c e := by unfold safe at h; grind
  rcases cases with m|m|m|m|m
  · have eq := tieEq ha hb ha hc he hd m
    have u : T b e a = T c d a := by
      rw [frontT a b e, frontT a c d]
      exact eq
    have step := tieShift hb (b:=c) (c:=d) (d:=e) bc cd de ha u
    have tb := step.2 b ab
    rw [midT b b e, frontT b c d] at tb
    have tc := step.2 c (by grind)
    rw [midT b c e, midT c c d] at tc
    have td := step.2 d (by grind)
    rw [midT b d e] at td
    have te := step.2 e (by grind)
    have tf := step.2 f (by grind)
    exact .inl ⟨eq,tb,tc,td,te,tf⟩
  · have eq := tieEq ha hb hb hc he hd m
    have u : T a e b = T c d b := by
      rw [midT a b e, frontT b c d]
      exact eq
    have step := tieShift ha (b:=c) (c:=d) (d:=e) (by grind) cd de hb u
    have ta := step.1 a ha ab
    rw [midT a a e, frontT a c d] at ta
    have tc := step.2 c bc
    rw [midT a c e, midT c c d] at tc
    have td := step.2 d (by grind)
    rw [midT a d e] at td
    have te := step.2 e (by grind)
    have tf := step.2 f (by grind)
    exact .inr (.inl ⟨eq,ta,tc,td,te,tf⟩)
  · have eq := tieEq ha hc hb hc he hd m
    have u : T a e c = T b d c := by
      rw [midT a c e, midT b c d]
      exact eq
    have step := tieShift ha (b:=b) (c:=d) (d:=e) ab (by grind) de hc u
    have ta := step.1 a ha (by grind)
    rw [midT a a e, frontT a b d] at ta
    have tb := step.1 b hb bc
    rw [midT a b e, midT b b d] at tb
    have td := step.2 d cd
    rw [midT a d e] at td
    have te := step.2 e (by grind)
    have tf := step.2 f (by grind)
    exact .inr (.inr (.inl ⟨eq,ta,tb,td,te,tf⟩))
  · have eq := tieEq ha hd hb hc he hd m
    have u : T a e d = T b c d := by
      rw [midT a d e]
      exact eq
    have step := tieShift ha (b:=b) (c:=c) (d:=e) ab bc (by grind) hd u
    have ta := step.1 a ha (by grind)
    rw [midT a a e, frontT a b c] at ta
    have tb := step.1 b hb (by grind)
    rw [midT a b e, midT b b c] at tb
    have tc := step.1 c hc cd
    rw [midT a c e] at tc
    have te := step.2 e de
    have tf := step.2 f (by grind)
    exact .inr (.inr (.inr (.inl ⟨eq,ta,tb,tc,te,tf⟩)))
  · have eq := tieEq ha hd hb hc he he m
    have u : T a d e = T b c e := by
      exact eq
    have step := tieShift ha (b:=b) (c:=c) (d:=d) ab bc cd he u
    have ta := step.1 a ha (by grind)
    rw [midT a a d, frontT a b c] at ta
    have tb := step.1 b hb (by grind)
    rw [midT a b d, midT b b c] at tb
    have tc := step.1 c hc (by grind)
    rw [midT a c d] at tc
    have td := step.1 d hd de
    have tf := step.2 f ef
    exact .inr (.inr (.inr (.inr (⟨eq,ta,tb,tc,td,tf⟩))))

theorem block1 {a b c d e f : K} (ha : 1 ≤ a)
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f)
    (h : ¬ safe a b c d f) :
    (T a b f = T a c d ∧ T b b f < T b c d ∧ T b c f < T c c d ∧ T b d f < T c d d ∧ T b e f < T c d e ∧ T b f f < T c d f) ∨
    (T a b f = T b c d ∧ T a c d < T a a f ∧ T a c f < T c c d ∧ T a d f < T c d d ∧ T a e f < T c d e ∧ T a f f < T c d f) ∨
    (T a c f = T b c d ∧ T a b d < T a a f ∧ T b b d < T a b f ∧ T a d f < T b d d ∧ T a e f < T b d e ∧ T a f f < T b d f) ∨
    (T a d f = T b c d ∧ T a b c < T a a f ∧ T b b c < T a b f ∧ T b c c < T a c f ∧ T a e f < T b c e ∧ T a f f < T b c f) ∨
    (T a d f = T b c f ∧ T a b c < T a a d ∧ T b b c < T a b d ∧ T b c c < T a c d ∧ T b c d < T a d d ∧ T b c e < T a d e) := by
  have hb : 1 ≤ b := by grind
  have hc : 1 ≤ c := by grind
  have hd : 1 ≤ d := by grind
  have he : 1 ≤ e := by grind
  have hf : 1 ≤ f := by grind
  have cases : F a b f = F a c d ∨ F a b f = F b c d ∨ F a c f = F b c d ∨ F a d f = F b c d ∨ F a d f = F b c f := by unfold safe at h; grind
  rcases cases with m|m|m|m|m
  · have eq := tieEq ha hb ha hc hf hd m
    have u : T b f a = T c d a := by
      rw [frontT a b f, frontT a c d]
      exact eq
    have step := tieShift hb (b:=c) (c:=d) (d:=f) bc cd (by grind) ha u
    have tb := step.2 b ab
    rw [midT b b f, frontT b c d] at tb
    have tc := step.2 c (by grind)
    rw [midT b c f, midT c c d] at tc
    have td := step.2 d (by grind)
    rw [midT b d f] at td
    have te := step.2 e (by grind)
    rw [midT b e f] at te
    have tf := step.2 f (by grind)
    exact .inl ⟨eq,tb,tc,td,te,tf⟩
  · have eq := tieEq ha hb hb hc hf hd m
    have u : T a f b = T c d b := by
      rw [midT a b f, frontT b c d]
      exact eq
    have step := tieShift ha (b:=c) (c:=d) (d:=f) (by grind) cd (by grind) hb u
    have ta := step.1 a ha ab
    rw [midT a a f, frontT a c d] at ta
    have tc := step.2 c bc
    rw [midT a c f, midT c c d] at tc
    have td := step.2 d (by grind)
    rw [midT a d f] at td
    have te := step.2 e (by grind)
    rw [midT a e f] at te
    have tf := step.2 f (by grind)
    exact .inr (.inl ⟨eq,ta,tc,td,te,tf⟩)
  · have eq := tieEq ha hc hb hc hf hd m
    have u : T a f c = T b d c := by
      rw [midT a c f, midT b c d]
      exact eq
    have step := tieShift ha (b:=b) (c:=d) (d:=f) ab (by grind) (by grind) hc u
    have ta := step.1 a ha (by grind)
    rw [midT a a f, frontT a b d] at ta
    have tb := step.1 b hb bc
    rw [midT a b f, midT b b d] at tb
    have td := step.2 d cd
    rw [midT a d f] at td
    have te := step.2 e (by grind)
    rw [midT a e f] at te
    have tf := step.2 f (by grind)
    exact .inr (.inr (.inl ⟨eq,ta,tb,td,te,tf⟩))
  · have eq := tieEq ha hd hb hc hf hd m
    have u : T a f d = T b c d := by
      rw [midT a d f]
      exact eq
    have step := tieShift ha (b:=b) (c:=c) (d:=f) ab bc (by grind) hd u
    have ta := step.1 a ha (by grind)
    rw [midT a a f, frontT a b c] at ta
    have tb := step.1 b hb (by grind)
    rw [midT a b f, midT b b c] at tb
    have tc := step.1 c hc cd
    rw [midT a c f] at tc
    have te := step.2 e de
    rw [midT a e f] at te
    have tf := step.2 f (by grind)
    exact .inr (.inr (.inr (.inl ⟨eq,ta,tb,tc,te,tf⟩)))
  · have eq := tieEq ha hd hb hc hf hf m
    have u : T a d f = T b c f := by
      exact eq
    have step := tieShift ha (b:=b) (c:=c) (d:=d) ab bc cd hf u
    have ta := step.1 a ha (by grind)
    rw [midT a a d, frontT a b c] at ta
    have tb := step.1 b hb (by grind)
    rw [midT a b d, midT b b c] at tb
    have tc := step.1 c hc (by grind)
    rw [midT a c d] at tc
    have td := step.1 d hd (by grind)
    have te := step.1 e he ef
    exact .inr (.inr (.inr (.inr (⟨eq,ta,tb,tc,td,te⟩))))

theorem block2 {a b c d e f : K} (ha : 1 ≤ a)
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f)
    (h : ¬ safe a b c e f) :
    (T a b f = T a c e ∧ T b b f < T b c e ∧ T b c f < T c c e ∧ T b d f < T c d e ∧ T b e f < T c e e ∧ T b f f < T c e f) ∨
    (T a b f = T b c e ∧ T a c e < T a a f ∧ T a c f < T c c e ∧ T a d f < T c d e ∧ T a e f < T c e e ∧ T a f f < T c e f) ∨
    (T a c f = T b c e ∧ T a b e < T a a f ∧ T b b e < T a b f ∧ T a d f < T b d e ∧ T a e f < T b e e ∧ T a f f < T b e f) ∨
    (T a e f = T b c e ∧ T a b c < T a a f ∧ T b b c < T a b f ∧ T b c c < T a c f ∧ T b c d < T a d f ∧ T a f f < T b c f) ∨
    (T a e f = T b c f ∧ T a b c < T a a e ∧ T b b c < T a b e ∧ T b c c < T a c e ∧ T b c d < T a d e ∧ T b c e < T a e e) := by
  have hb : 1 ≤ b := by grind
  have hc : 1 ≤ c := by grind
  have hd : 1 ≤ d := by grind
  have he : 1 ≤ e := by grind
  have hf : 1 ≤ f := by grind
  have cases : F a b f = F a c e ∨ F a b f = F b c e ∨ F a c f = F b c e ∨ F a e f = F b c e ∨ F a e f = F b c f := by unfold safe at h; grind
  rcases cases with m|m|m|m|m
  · have eq := tieEq ha hb ha hc hf he m
    have u : T b f a = T c e a := by
      rw [frontT a b f, frontT a c e]
      exact eq
    have step := tieShift hb (b:=c) (c:=e) (d:=f) bc (by grind) ef ha u
    have tb := step.2 b ab
    rw [midT b b f, frontT b c e] at tb
    have tc := step.2 c (by grind)
    rw [midT b c f, midT c c e] at tc
    have td := step.2 d (by grind)
    rw [midT b d f, midT c d e] at td
    have te := step.2 e (by grind)
    rw [midT b e f] at te
    have tf := step.2 f (by grind)
    exact .inl ⟨eq,tb,tc,td,te,tf⟩
  · have eq := tieEq ha hb hb hc hf he m
    have u : T a f b = T c e b := by
      rw [midT a b f, frontT b c e]
      exact eq
    have step := tieShift ha (b:=c) (c:=e) (d:=f) (by grind) (by grind) ef hb u
    have ta := step.1 a ha ab
    rw [midT a a f, frontT a c e] at ta
    have tc := step.2 c bc
    rw [midT a c f, midT c c e] at tc
    have td := step.2 d (by grind)
    rw [midT a d f, midT c d e] at td
    have te := step.2 e (by grind)
    rw [midT a e f] at te
    have tf := step.2 f (by grind)
    exact .inr (.inl ⟨eq,ta,tc,td,te,tf⟩)
  · have eq := tieEq ha hc hb hc hf he m
    have u : T a f c = T b e c := by
      rw [midT a c f, midT b c e]
      exact eq
    have step := tieShift ha (b:=b) (c:=e) (d:=f) ab (by grind) ef hc u
    have ta := step.1 a ha (by grind)
    rw [midT a a f, frontT a b e] at ta
    have tb := step.1 b hb bc
    rw [midT a b f, midT b b e] at tb
    have td := step.2 d cd
    rw [midT a d f, midT b d e] at td
    have te := step.2 e (by grind)
    rw [midT a e f] at te
    have tf := step.2 f (by grind)
    exact .inr (.inr (.inl ⟨eq,ta,tb,td,te,tf⟩))
  · have eq := tieEq ha he hb hc hf he m
    have u : T a f e = T b c e := by
      rw [midT a e f]
      exact eq
    have step := tieShift ha (b:=b) (c:=c) (d:=f) ab bc (by grind) he u
    have ta := step.1 a ha (by grind)
    rw [midT a a f, frontT a b c] at ta
    have tb := step.1 b hb (by grind)
    rw [midT a b f, midT b b c] at tb
    have tc := step.1 c hc (by grind)
    rw [midT a c f] at tc
    have td := step.1 d hd de
    rw [midT a d f] at td
    have tf := step.2 f ef
    exact .inr (.inr (.inr (.inl ⟨eq,ta,tb,tc,td,tf⟩)))
  · have eq := tieEq ha he hb hc hf hf m
    have u : T a e f = T b c f := by
      exact eq
    have step := tieShift ha (b:=b) (c:=c) (d:=e) ab bc (by grind) hf u
    have ta := step.1 a ha (by grind)
    rw [midT a a e, frontT a b c] at ta
    have tb := step.1 b hb (by grind)
    rw [midT a b e, midT b b c] at tb
    have tc := step.1 c hc (by grind)
    rw [midT a c e] at tc
    have td := step.1 d hd (by grind)
    rw [midT a d e] at td
    have te := step.1 e he ef
    exact .inr (.inr (.inr (.inr (⟨eq,ta,tb,tc,td,te⟩))))

theorem block3 {a b c d e f : K} (ha : 1 ≤ a)
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f)
    (h : ¬ safe a b d e f) :
    (T a b f = T a d e ∧ T b b f < T b d e ∧ T b c f < T c d e ∧ T b d f < T d d e ∧ T b e f < T d e e ∧ T b f f < T d e f) ∨
    (T a b f = T b d e ∧ T a d e < T a a f ∧ T a c f < T c d e ∧ T a d f < T d d e ∧ T a e f < T d e e ∧ T a f f < T d e f) ∨
    (T a d f = T b d e ∧ T a b e < T a a f ∧ T b b e < T a b f ∧ T b c e < T a c f ∧ T a e f < T b e e ∧ T a f f < T b e f) ∨
    (T a e f = T b d e ∧ T a b d < T a a f ∧ T b b d < T a b f ∧ T b c d < T a c f ∧ T b d d < T a d f ∧ T a f f < T b d f) ∨
    (T a e f = T b d f ∧ T a b d < T a a e ∧ T b b d < T a b e ∧ T b c d < T a c e ∧ T b d d < T a d e ∧ T b d e < T a e e) := by
  have hb : 1 ≤ b := by grind
  have hc : 1 ≤ c := by grind
  have hd : 1 ≤ d := by grind
  have he : 1 ≤ e := by grind
  have hf : 1 ≤ f := by grind
  have cases : F a b f = F a d e ∨ F a b f = F b d e ∨ F a d f = F b d e ∨ F a e f = F b d e ∨ F a e f = F b d f := by unfold safe at h; grind
  rcases cases with m|m|m|m|m
  · have eq := tieEq ha hb ha hd hf he m
    have u : T b f a = T d e a := by
      rw [frontT a b f, frontT a d e]
      exact eq
    have step := tieShift hb (b:=d) (c:=e) (d:=f) (by grind) de ef ha u
    have tb := step.2 b ab
    rw [midT b b f, frontT b d e] at tb
    have tc := step.2 c (by grind)
    rw [midT b c f, frontT c d e] at tc
    have td := step.2 d (by grind)
    rw [midT b d f, midT d d e] at td
    have te := step.2 e (by grind)
    rw [midT b e f] at te
    have tf := step.2 f (by grind)
    exact .inl ⟨eq,tb,tc,td,te,tf⟩
  · have eq := tieEq ha hb hb hd hf he m
    have u : T a f b = T d e b := by
      rw [midT a b f, frontT b d e]
      exact eq
    have step := tieShift ha (b:=d) (c:=e) (d:=f) (by grind) de ef hb u
    have ta := step.1 a ha ab
    rw [midT a a f, frontT a d e] at ta
    have tc := step.2 c bc
    rw [midT a c f, frontT c d e] at tc
    have td := step.2 d (by grind)
    rw [midT a d f, midT d d e] at td
    have te := step.2 e (by grind)
    rw [midT a e f] at te
    have tf := step.2 f (by grind)
    exact .inr (.inl ⟨eq,ta,tc,td,te,tf⟩)
  · have eq := tieEq ha hd hb hd hf he m
    have u : T a f d = T b e d := by
      rw [midT a d f, midT b d e]
      exact eq
    have step := tieShift ha (b:=b) (c:=e) (d:=f) ab (by grind) ef hd u
    have ta := step.1 a ha (by grind)
    rw [midT a a f, frontT a b e] at ta
    have tb := step.1 b hb (by grind)
    rw [midT a b f, midT b b e] at tb
    have tc := step.1 c hc cd
    rw [midT a c f, midT b c e] at tc
    have te := step.2 e de
    rw [midT a e f] at te
    have tf := step.2 f (by grind)
    exact .inr (.inr (.inl ⟨eq,ta,tb,tc,te,tf⟩))
  · have eq := tieEq ha he hb hd hf he m
    have u : T a f e = T b d e := by
      rw [midT a e f]
      exact eq
    have step := tieShift ha (b:=b) (c:=d) (d:=f) ab (by grind) (by grind) he u
    have ta := step.1 a ha (by grind)
    rw [midT a a f, frontT a b d] at ta
    have tb := step.1 b hb (by grind)
    rw [midT a b f, midT b b d] at tb
    have tc := step.1 c hc (by grind)
    rw [midT a c f, midT b c d] at tc
    have td := step.1 d hd de
    rw [midT a d f] at td
    have tf := step.2 f ef
    exact .inr (.inr (.inr (.inl ⟨eq,ta,tb,tc,td,tf⟩)))
  · have eq := tieEq ha he hb hd hf hf m
    have u : T a e f = T b d f := by
      exact eq
    have step := tieShift ha (b:=b) (c:=d) (d:=e) ab (by grind) de hf u
    have ta := step.1 a ha (by grind)
    rw [midT a a e, frontT a b d] at ta
    have tb := step.1 b hb (by grind)
    rw [midT a b e, midT b b d] at tb
    have tc := step.1 c hc (by grind)
    rw [midT a c e, midT b c d] at tc
    have td := step.1 d hd (by grind)
    rw [midT a d e] at td
    have te := step.1 e he ef
    exact .inr (.inr (.inr (.inr (⟨eq,ta,tb,tc,td,te⟩))))

theorem block4 {a b c d e f : K} (ha : 1 ≤ a)
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f)
    (h : ¬ safe a c d e f) :
    (T a c f = T a d e ∧ T b c f < T b d e ∧ T c c f < T c d e ∧ T c d f < T d d e ∧ T c e f < T d e e ∧ T c f f < T d e f) ∨
    (T a c f = T c d e ∧ T a d e < T a a f ∧ T b d e < T a b f ∧ T a d f < T d d e ∧ T a e f < T d e e ∧ T a f f < T d e f) ∨
    (T a d f = T c d e ∧ T a c e < T a a f ∧ T b c e < T a b f ∧ T c c e < T a c f ∧ T a e f < T c e e ∧ T a f f < T c e f) ∨
    (T a e f = T c d e ∧ T a c d < T a a f ∧ T b c d < T a b f ∧ T c c d < T a c f ∧ T c d d < T a d f ∧ T a f f < T c d f) ∨
    (T a e f = T c d f ∧ T a c d < T a a e ∧ T b c d < T a b e ∧ T c c d < T a c e ∧ T c d d < T a d e ∧ T c d e < T a e e) := by
  have hb : 1 ≤ b := by grind
  have hc : 1 ≤ c := by grind
  have hd : 1 ≤ d := by grind
  have he : 1 ≤ e := by grind
  have hf : 1 ≤ f := by grind
  have cases : F a c f = F a d e ∨ F a c f = F c d e ∨ F a d f = F c d e ∨ F a e f = F c d e ∨ F a e f = F c d f := by unfold safe at h; grind
  rcases cases with m|m|m|m|m
  · have eq := tieEq ha hc ha hd hf he m
    have u : T c f a = T d e a := by
      rw [frontT a c f, frontT a d e]
      exact eq
    have step := tieShift hc (b:=d) (c:=e) (d:=f) cd de ef ha u
    have tb := step.2 b ab
    rw [frontT b c f, frontT b d e] at tb
    have tc := step.2 c (by grind)
    rw [midT c c f, frontT c d e] at tc
    have td := step.2 d (by grind)
    rw [midT c d f, midT d d e] at td
    have te := step.2 e (by grind)
    rw [midT c e f] at te
    have tf := step.2 f (by grind)
    exact .inl ⟨eq,tb,tc,td,te,tf⟩
  · have eq := tieEq ha hc hc hd hf he m
    have u : T a f c = T d e c := by
      rw [midT a c f, frontT c d e]
      exact eq
    have step := tieShift ha (b:=d) (c:=e) (d:=f) (by grind) de ef hc u
    have ta := step.1 a ha (by grind)
    rw [midT a a f, frontT a d e] at ta
    have tb := step.1 b hb bc
    rw [midT a b f, frontT b d e] at tb
    have td := step.2 d cd
    rw [midT a d f, midT d d e] at td
    have te := step.2 e (by grind)
    rw [midT a e f] at te
    have tf := step.2 f (by grind)
    exact .inr (.inl ⟨eq,ta,tb,td,te,tf⟩)
  · have eq := tieEq ha hd hc hd hf he m
    have u : T a f d = T c e d := by
      rw [midT a d f, midT c d e]
      exact eq
    have step := tieShift ha (b:=c) (c:=e) (d:=f) (by grind) (by grind) ef hd u
    have ta := step.1 a ha (by grind)
    rw [midT a a f, frontT a c e] at ta
    have tb := step.1 b hb (by grind)
    rw [midT a b f, frontT b c e] at tb
    have tc := step.1 c hc cd
    rw [midT a c f, midT c c e] at tc
    have te := step.2 e de
    rw [midT a e f] at te
    have tf := step.2 f (by grind)
    exact .inr (.inr (.inl ⟨eq,ta,tb,tc,te,tf⟩))
  · have eq := tieEq ha he hc hd hf he m
    have u : T a f e = T c d e := by
      rw [midT a e f]
      exact eq
    have step := tieShift ha (b:=c) (c:=d) (d:=f) (by grind) cd (by grind) he u
    have ta := step.1 a ha (by grind)
    rw [midT a a f, frontT a c d] at ta
    have tb := step.1 b hb (by grind)
    rw [midT a b f, frontT b c d] at tb
    have tc := step.1 c hc (by grind)
    rw [midT a c f, midT c c d] at tc
    have td := step.1 d hd de
    rw [midT a d f] at td
    have tf := step.2 f ef
    exact .inr (.inr (.inr (.inl ⟨eq,ta,tb,tc,td,tf⟩)))
  · have eq := tieEq ha he hc hd hf hf m
    have u : T a e f = T c d f := by
      exact eq
    have step := tieShift ha (b:=c) (c:=d) (d:=e) (by grind) cd de hf u
    have ta := step.1 a ha (by grind)
    rw [midT a a e, frontT a c d] at ta
    have tb := step.1 b hb (by grind)
    rw [midT a b e, frontT b c d] at tb
    have tc := step.1 c hc (by grind)
    rw [midT a c e, midT c c d] at tc
    have td := step.1 d hd (by grind)
    rw [midT a d e] at td
    have te := step.1 e he ef
    exact .inr (.inr (.inr (.inr (⟨eq,ta,tb,tc,td,te⟩))))

theorem block5 {a b c d e f : K} (ha : 1 ≤ a)
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f)
    (h : ¬ safe b c d e f) :
    (T b c f = T b d e ∧ T a d e < T a c f ∧ T c c f < T c d e ∧ T c d f < T d d e ∧ T c e f < T d e e ∧ T c f f < T d e f) ∨
    (T b c f = T c d e ∧ T a d e < T a b f ∧ T b d e < T b b f ∧ T b d f < T d d e ∧ T b e f < T d e e ∧ T b f f < T d e f) ∨
    (T b d f = T c d e ∧ T a c e < T a b f ∧ T b c e < T b b f ∧ T c c e < T b c f ∧ T b e f < T c e e ∧ T b f f < T c e f) ∨
    (T b e f = T c d e ∧ T a c d < T a b f ∧ T b c d < T b b f ∧ T c c d < T b c f ∧ T c d d < T b d f ∧ T b f f < T c d f) ∨
    (T b e f = T c d f ∧ T a c d < T a b e ∧ T b c d < T b b e ∧ T c c d < T b c e ∧ T c d d < T b d e ∧ T c d e < T b e e) := by
  have hb : 1 ≤ b := by grind
  have hc : 1 ≤ c := by grind
  have hd : 1 ≤ d := by grind
  have he : 1 ≤ e := by grind
  have hf : 1 ≤ f := by grind
  have cases : F b c f = F b d e ∨ F b c f = F c d e ∨ F b d f = F c d e ∨ F b e f = F c d e ∨ F b e f = F c d f := by unfold safe at h; grind
  rcases cases with m|m|m|m|m
  · have eq := tieEq hb hc hb hd hf he m
    have u : T c f b = T d e b := by
      rw [frontT b c f, frontT b d e]
      exact eq
    have step := tieShift hc (b:=d) (c:=e) (d:=f) cd de ef hb u
    have ta := step.1 a ha ab
    rw [frontT a c f, frontT a d e] at ta
    have tc := step.2 c bc
    rw [midT c c f, frontT c d e] at tc
    have td := step.2 d (by grind)
    rw [midT c d f, midT d d e] at td
    have te := step.2 e (by grind)
    rw [midT c e f] at te
    have tf := step.2 f (by grind)
    exact .inl ⟨eq,ta,tc,td,te,tf⟩
  · have eq := tieEq hb hc hc hd hf he m
    have u : T b f c = T d e c := by
      rw [midT b c f, frontT c d e]
      exact eq
    have step := tieShift hb (b:=d) (c:=e) (d:=f) (by grind) de ef hc u
    have ta := step.1 a ha (by grind)
    rw [frontT a b f, frontT a d e] at ta
    have tb := step.1 b hb bc
    rw [midT b b f, frontT b d e] at tb
    have td := step.2 d cd
    rw [midT b d f, midT d d e] at td
    have te := step.2 e (by grind)
    rw [midT b e f] at te
    have tf := step.2 f (by grind)
    exact .inr (.inl ⟨eq,ta,tb,td,te,tf⟩)
  · have eq := tieEq hb hd hc hd hf he m
    have u : T b f d = T c e d := by
      rw [midT b d f, midT c d e]
      exact eq
    have step := tieShift hb (b:=c) (c:=e) (d:=f) bc (by grind) ef hd u
    have ta := step.1 a ha (by grind)
    rw [frontT a b f, frontT a c e] at ta
    have tb := step.1 b hb (by grind)
    rw [midT b b f, frontT b c e] at tb
    have tc := step.1 c hc cd
    rw [midT b c f, midT c c e] at tc
    have te := step.2 e de
    rw [midT b e f] at te
    have tf := step.2 f (by grind)
    exact .inr (.inr (.inl ⟨eq,ta,tb,tc,te,tf⟩))
  · have eq := tieEq hb he hc hd hf he m
    have u : T b f e = T c d e := by
      rw [midT b e f]
      exact eq
    have step := tieShift hb (b:=c) (c:=d) (d:=f) bc cd (by grind) he u
    have ta := step.1 a ha (by grind)
    rw [frontT a b f, frontT a c d] at ta
    have tb := step.1 b hb (by grind)
    rw [midT b b f, frontT b c d] at tb
    have tc := step.1 c hc (by grind)
    rw [midT b c f, midT c c d] at tc
    have td := step.1 d hd de
    rw [midT b d f] at td
    have tf := step.2 f ef
    exact .inr (.inr (.inr (.inl ⟨eq,ta,tb,tc,td,tf⟩)))
  · have eq := tieEq hb he hc hd hf hf m
    have u : T b e f = T c d f := by
      exact eq
    have step := tieShift hb (b:=c) (c:=d) (d:=e) bc cd de hf u
    have ta := step.1 a ha (by grind)
    rw [frontT a b e, frontT a c d] at ta
    have tb := step.1 b hb (by grind)
    rw [midT b b e, frontT b c d] at tb
    have tc := step.1 c hc (by grind)
    rw [midT b c e, midT c c d] at tc
    have td := step.1 d hd (by grind)
    rw [midT b d e] at td
    have te := step.1 e he ef
    exact .inr (.inr (.inr (.inr (⟨eq,ta,tb,tc,td,te⟩))))

theorem sixOrdered {a b c d e f : K} (ha : 1 ≤ a)
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f) :
    safe a b c d e ∨ safe a b c d f ∨ safe a b c e f ∨ safe a b d e f ∨ safe a c d e f ∨ safe b c d e f := by
  apply Classical.byContradiction
  intro no
  have hb : 1 ≤ b := by grind
  have hc : 1 ≤ c := by grind
  have hd : 1 ≤ d := by grind
  have he : 1 ≤ e := by grind
  have hf : 1 ≤ f := by grind
  have k0 := block0 ha ab bc cd de ef (by intro h; exact no (.inl h))
  have k1 := block1 ha ab bc cd de ef (by intro h; exact no (.inr (.inl h)))
  have k2 := block2 ha ab bc cd de ef (by intro h; exact no (.inr (.inr (.inl h))))
  have k3 := block3 ha ab bc cd de ef (by intro h; exact no (.inr (.inr (.inr (.inl h)))))
  have k4 := block4 ha ab bc cd de ef (by intro h; exact no (.inr (.inr (.inr (.inr (.inl h))))))
  have k5 := block5 ha ab bc cd de ef (by intro h; exact no (.inr (.inr (.inr (.inr (.inr (h)))))))
  apply impossible (M:=Weight K)
    (aa:=W a a) (ab:=W a b) (ac:=W a c) (ad:=W a d) (ae:=W a e) (af:=W a f)
    (bb:=W b b) (bc:=W b c) (bd:=W b d) (be:=W b e) (bf:=W b f)
    (cc:=W c c) (cd:=W c d) (ce:=W c e) (cf:=W c f)
    (dd:=W d d) (de:=W d e) (df:=W d f)
    (ee:=W e e) (ef:=W e f)
    (ff:=W f f)
    (wm ha ha ab)
    (by have u := wd ha ha ab ab; rw [ws b a] at u; exact u)
    (wd ha hb ab bc)
    (wd ha hc ab cd)
    (wd ha hd ab de)
    (wd ha he ab ef)
    (wm ha hb bc)
    (by have u := wd hb hb bc bc; rw [ws c b] at u; exact u)
    (wd hb hc bc cd)
    (wd hb hd bc de)
    (wd hb he bc ef)
    (wm ha hc cd)
    (by have u := wd hc hc cd cd; rw [ws d c] at u; exact u)
    (wd hc hd cd de)
    (wd hc he cd ef)
    (wm ha hd de)
    (by have u := wd hd hd de de; rw [ws e d] at u; exact u)
    (wd hd he de ef)
    (wm ha he ef)
    (by have u := wd he he ef ef; rw [ws f e] at u; exact u)
    (wu ha hb (j:=c) bc)
    (wu ha ha (j:=d) (by grind))
    (wu ha ha (j:=c) (by grind))
    k0 k1 k2 k3 k4 k5
end
end Sites827.Rect.Six
namespace Sites827.Rect
open Plane827 HullLoss827 Lean.Grind
noncomputable section
open Classical
set_option maxHeartbeats 900000
variable {K : Type} [Field K]
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem selectSix (g : V → K) (xs : List V) (nd : xs.Nodup) (len : 6 ≤ xs.length)
    (lo : ∀ i ∈ xs, 1 ≤ g i) (inj : ∀ i ∈ xs, ∀ j ∈ xs, g i = g j → i=j) :
    ∃ a b c d e : V, [a,b,c,d,e] ⊆ xs ∧ [a,b,c,d,e].Nodup ∧
      (values (g a) (g b) (g c) (g d) (g e)).Nodup := by
  let le := fun i j => decide (g i ≤ g j)
  have perm := List.mergeSort_perm xs le
  have pair := List.pairwise_mergeSort (le:=le) (by intro a b c; simp [le];grind)
    (by intro a b; simp [le];grind) xs
  have sorted : (xs.mergeSort le).Pairwise (fun i j => g i < g j) := by
    apply List.Pairwise.imp_of_mem _ (pair.and (perm.nodup_iff.mpr nd))
    intro a b ha hb hh
    have u : g a ≤ g b := of_decide_eq_true hh.1
    have v := inj a (perm.mem_iff.mp ha) b (perm.mem_iff.mp hb)
    have w := hh.2
    grind
  generalize he : xs.mergeSort le = ys at sorted perm
  have size := perm.length_eq
  match ys with
  | [] | [_] | [_,_] | [_,_,_] => simp at size; omega

  | [_,_,_,_] | [_,_,_,_,_] => simp at size; omega
  | a::b::c::d::e::f::rest =>
    simp only [List.pairwise_cons] at sorted
    have low := lo a (perm.mem_iff.mp (by simp))
    have ab := sorted.1 b (by simp)
    have bc := sorted.2.1 c (by simp)
    have cd := sorted.2.2.1 d (by simp)
    have de := sorted.2.2.2.1 e (by simp)
    have ef := sorted.2.2.2.2.1 f (by simp)

    have lb : 1 ≤ g b := by grind
    have ac : g a < g c := by grind
    have bd : g b < g d := by grind
    have ce : g c < g e := by grind
    have df : g d < g f := by grind
    rcases Six.sixOrdered low ab bc cd de ef with h|h|h|h|h|h
    · refine ⟨a,b,c,d,e,?_,labelFive g ab bc cd de,distinct low ab bc cd de h⟩
      intro i m; apply perm.mem_iff.mp; simp at m ⊢; grind
    · refine ⟨a,b,c,d,f,?_,labelFive g ab bc cd df,distinct low ab bc cd df h⟩
      intro i m; apply perm.mem_iff.mp; simp at m ⊢; grind
    · refine ⟨a,b,c,e,f,?_,labelFive g ab bc ce ef,distinct low ab bc ce ef h⟩
      intro i m; apply perm.mem_iff.mp; simp at m ⊢; grind
    · refine ⟨a,b,d,e,f,?_,labelFive g ab bd de ef,distinct low ab bd de ef h⟩
      intro i m; apply perm.mem_iff.mp; simp at m ⊢; grind
    · refine ⟨a,c,d,e,f,?_,labelFive g ac cd de ef,distinct low ac cd de ef h⟩
      intro i m; apply perm.mem_iff.mp; simp at m ⊢; grind
    · refine ⟨b,c,d,e,f,?_,labelFive g bc cd de ef,distinct lb bc cd de ef h⟩
      intro i m; apply perm.mem_iff.mp; simp at m ⊢; grind

theorem rainbow11 (S : Config K) (A : Chart K) (xs : List V) (nd : xs.Nodup)
    (onC : ∀ i ∈ xs, A.On (S.pt i)) (uniq : (xs.map (sqParam S A)).Nodup)
    (len : 11 ≤ xs.length) :
    ∃ zs : List V, zs ⊆ xs ∧ zs.Nodup ∧ zs.length=5 ∧ ¬S.witness zs := by
  let x := fun i => A.X (S.pt i)
  let y := fun i => A.Y (S.pt i)
  obtain ⟨ys,sub,ny,ly,side⟩ := half xs nd (fun i => 1 ≤ x i ^ 2)
  have size : 6 ≤ ys.length := by omega
  have inv (i : V) (m : i ∈ ys) : x i * y i = 1 := onC i (sub m)
  have inj (i : V) (m : i ∈ ys) (j : V) (n : j ∈ ys) (u : x i ^ 2 = x j ^ 2) : i=j :=
    mapUniq _ _ uniq (sub m) (sub n) u
  rcases side with lo|hi
  · obtain ⟨a,b,c,d,e,t,n,h⟩ := selectSix (fun i => x i ^ 2) ys ny size lo inj
    exact ⟨_,fun _ m => sub (t m),n,rfl,rainbowWithin S A.sim (fun i m => inv i (t m)) h⟩
  · have iy (i : V) (m : i ∈ ys) (j : V) (n : j ∈ ys) (u : y i ^ 2 = y j ^ 2) : i=j := by
      apply inj i m j n
      have := inv i m; have := inv j n; grind
    obtain ⟨a,b,c,d,e,t,n,h⟩ := selectSix (fun i => y i ^ 2) ys ny size
      (fun i m => dual _ _ (inv i m) (hi i m)) iy
    let U := fun p => (A.Y p,A.X p)
    have su : Similar U (A.u^2+A.v^2) := by
      refine ⟨A.nz,fun p q => ?_⟩
      rw [← A.sim.2]; simp only [U,Chart.coord,Plane827.d]; grind
    refine ⟨_,fun _ m => sub (t m),n,rfl,rainbowWithin S su ?_ h⟩
    intro i m
    change y i * x i=1
    have := inv i (t m); grind

/-- The selected five sites lie in xs, regardless of any sites outside it. -/
theorem rainbow21 (S : Config K) (A : Chart K) (xs : List V) (nd : xs.Nodup)
    (onC : ∀ i ∈ xs, A.On (S.pt i)) (len : 21 ≤ xs.length) :
    ∃ zs : List V, zs ⊆ xs ∧ zs.Nodup ∧ zs.length=5 ∧ ¬S.witness zs := by
  obtain ⟨ys,ps,sub,ny,sy,np,sp,_,eq⟩ := representatives S A xs nd onC
  have bound := np.length_le_of_subset sp
  rw [endsLen] at bound
  obtain ⟨zs,inc,n,l,h⟩ := rainbow11 S A ys ny (fun i m => onC i (sub m)) sy (by omega)
  exact ⟨zs,fun _ m => sub (inc m),n,l,h⟩

theorem curveCap20 (S : Config K) (bad : S.Counter) (A : Chart K) :
    (sitesOn S A).length ≤ 20 := by
  by_cases h : 21 ≤ (sitesOn S A).length
  · obtain ⟨zs,_,n,l,no⟩ := rainbow21 S A _ ((List.nodup_finRange _).filter _)
      (fun _ m => of_decide_eq_true (List.mem_filter.mp m).2) h
    exact False.elim (no (bad zs n l))
  · omega

theorem antipodal10 (S : Config K) (bad : S.Counter) (A : Chart K)
    (xs : List V) (nd : xs.Nodup) (onC : ∀ i ∈ xs, A.On (S.pt i)) :
    ∃ ps, Paired S A xs ps ∧ xs.length ≤ 10 + ps.length ∧ 2*ps.length ≤ xs.length := by
  obtain ⟨ys,ps,sub,ny,sy,np,sp,opp,len⟩ := representatives S A xs nd onC
  have small : ys.length ≤ 10 := by
    by_cases h : 11 ≤ ys.length
    · obtain ⟨zs,_,n,l,no⟩ := rainbow11 S A ys ny (fun i m => onC i (sub m)) sy h
      exact False.elim (no (bad zs n l))
    · omega
  have cap := np.length_le_of_subset sp
  rw [endsLen] at cap
  exact ⟨ps,⟨np,sp,opp⟩,by omega,cap⟩


theorem noDense (S : Config K) (root : ∀ z : K, 0 < z → ∃ w, w*w=z)
    (bad : S.Counter) (c e : V) : ¬Dense S c e := by
  intro h
  obtain ⟨A,u,_⟩ := denseChart S root h
  change 21 ≤ (sitesOn S A).length at u
  have := curveCap20 S bad A
  omega

theorem cap289 (S : Config K) (root : ∀ z : K, 0 < z → ∃ w, w*w=z)
    (bad : S.Counter) (c e : V) (ne : c ≠ e) :
    sides (link S c e) (others c e) ≤ 289 := by
  have z : ¬ 290 ≤ sides (link S c e) (others c e) :=
    fun m => noDense S root bad c e ⟨ne,m⟩
  omega

#print axioms Six.impossible
/-- Five distinct parameters at least one can give a tie. Hence six is
optimal for this ordered-parameter selection statement. -/
theorem fiveTie :
    let a : Rat := 1
    let b : Rat := 25/24
    let c : Rat := 20/19
    let d : Rat := 10/9
    let e : Rat := 28/25
    a < b ∧ b < c ∧ c < d ∧ d < e ∧ F a b e = 4823/600 ∧ F a c d = 4823/600 ∧
      ¬ (values a b c d e).Nodup := by
  dsimp only
  have q : F (1 : Rat) (25/24) (28/25) = 4823/600 := by decide +kernel
  have r : F (1 : Rat) (20/19) (10/9) = 4823/600 := by decide +kernel
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,q,r,?_⟩
  simp only [values,List.nodup_cons,List.mem_cons,q,r]
  grind

#print axioms fiveTie
#print axioms Six.sixOrdered
#print axioms selectSix
#print axioms rainbow11
#print axioms rainbow21
#print axioms curveCap20
#print axioms antipodal10
#print axioms noDense
#print axioms cap289
end
end Sites827.Rect
namespace Sites827.Rect
open Plane827 HullLoss827 Lean.Grind
noncomputable section
open Classical
set_option maxHeartbeats 1400000
variable {K : Type} [Field K] [IsCharP K 0]
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

def realPart (p : Pt K) := p.1^2-p.2^2
def height (p : Pt K) := 2*(p.1*p.2-1)
def spin (u v : K) (p : Pt K) : Pt K := (u*p.1+v*p.2,u*p.2-v*p.1)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [IsCharP K 0] in
theorem spinEq (u v : K) (p q c : Pt K) (n : u^2+v^2 ≠ 0)
    (tc : spin u v c=(1,0)) (hc : c.1*c.2=1)
    (h : let a := spin u v p
         let b := spin u v q
         b.1*b.2*(a.1*a.1-a.2*a.2-1)=a.1*a.2*(b.1*b.1-b.2*b.2-1)) :
    height q*(realPart p-realPart c)=height p*(realPart q-realPart c) := by
  let A := u^2-v^2
  let B := 2*u*v
  have det : A^2+B^2 ≠ 0 := by
    have e : A^2+B^2=(u^2+v^2)^2 := by unfold A B; grind
    rw [e]; grind
  have tr (x : Pt K) :
      realPart (spin u v x)-1=A*(realPart x-realPart c)+B*height x ∧
      2*(spin u v x).1*(spin u v x).2=A*height x-B*(realPart x-realPart c) := by
    have t : u*c.1+v*c.2=1 := congrArg Prod.fst tc
    have z : u*c.2-v*c.1=0 := congrArg Prod.snd tc
    simp only [realPart,height,A,B,spin]; grind
  have e : 2*(spin u v q).1*(spin u v q).2*(realPart (spin u v p)-1) =
      2*(spin u v p).1*(spin u v p).2*(realPart (spin u v q)-1) := by
    unfold realPart; dsimp only at h; grind
  rw [(tr q).2,(tr p).1,(tr p).2,(tr q).1] at e
  have cancel (a b x y z w : K) (nz : a^2+b^2 ≠ 0)
      (eq : (a*w-b*z)*(a*x+b*y)=(a*y-b*x)*(a*z+b*w)) : w*x=y*z := by
    have m : (a^2+b^2)*(w*x-y*z)=0 := by grind
    grind
  exact cancel _ _ _ _ _ _ det e

def EndPair (S : Config K) (A : Chart K) (p : V × V) :=
  p.1 < p.2 ∧ A.Opp (S.pt p.1) (S.pt p.2) ∧ A.On (S.pt p.1) ∧ A.On (S.pt p.2)

theorem projected (S : Config K) (A : Chart K) {p : V × V} (hp : EndPair S A p)
    {i j : V} (h : link S p.1 p.2 i j) :
    let P := fun i => A.coord (S.pt i)
    height (P j)*(realPart (P i)-realPart (P p.1)) =
    height (P i)*(realPart (P j)-realPart (P p.1)) := by
  let c := A.coord (S.pt p.1)
  let r := c.1^2+c.2^2
  have hc : c.1*c.2=1 := hp.2.2.1
  have n : r ≠ 0 := by
    have h1 : c.1 ≠ 0 := by grind
    have pos := OrderedRing.mul_pos_iff.mpr (show 0<c.1 ∧ 0<c.1 ∨ c.1<0 ∧ c.1<0 by grind)
    have := OrderedRing.sq_nonneg (a:=c.2)
    unfold r; grind
  let u := c.1/r
  let v := c.2/r
  have m : u*r=c.1 := by unfold u; grind
  have k : v*r=c.2 := by unfold v; grind
  have uv : u^2+v^2 ≠ 0 := by
    have eq : (u^2+v^2)*r^2=r := by
      calc
        _ = (u*r)^2+(v*r)^2 := by grind
        _ = _ := by rw [m,k]
    grind
  have tc : spin u v c=(1,0) := by
    apply Prod.ext <;> simp only [spin] <;> unfold r at * <;> grind
  let T := fun x => spin u v (A.coord x)
  have st : Similar T ((u^2+v^2)*(A.u^2+A.v^2)) := by
    refine ⟨by have := A.nz; grind,fun x y => ?_⟩
    rw [Semiring.mul_assoc,← A.sim.2]
    simp only [T,d,spin]; grind
  have te : T (S.pt p.2)=(-1,0) := by
    have x : c.1+(A.coord (S.pt p.2)).1=0 := hp.2.1.1
    have y : c.2+(A.coord (S.pt p.2)).2=0 := hp.2.1.2
    have t : u*c.1+v*c.2=1 := congrArg Prod.fst tc
    have z : u*c.2-v*c.1=0 := congrArg Prod.snd tc
    apply Prod.ext <;> simp only [T,spin] <;> grind
  exact spinEq u v _ _ c uv tc hc (linkEq S (Fin.ne_of_lt hp.1) st tc te h)

theorem squareFibres {p q : Pt K} (r : realPart p = realPart q) (h : height p = height q)
    (n : p ≠ q) : p.1+q.1=0 ∧ p.2+q.2=0 := by
  have pos := distPositive p q n
  unfold d at pos
  unfold realPart at r; unfold height at h
  exact linear (p.1-q.1) (-(p.2-q.2)) (p.2-q.2) (p.1-q.1) _ _
    (by have z : (p.1-q.1)*(p.1-q.1)-(-(p.2-q.2))*(p.2-q.2)=(p.1-q.1)^2+(p.2-q.2)^2 := by grind
        rw [z]; grind) (by grind) (by grind)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem hZero (S : Config K) (A : Chart K) (i : V) :
    height (A.coord (S.pt i))=0 ↔ A.On (S.pt i) := by
  simp only [height,Chart.coord,Chart.On]; grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [IsCharP K 0] in
theorem chartInj (S : Config K) (A : Chart K) {i j : V}
    (h : A.coord (S.pt i)=A.coord (S.pt j)) : i=j :=
  S.inj (A.unique (congrArg Prod.fst h) (congrArg Prod.snd h))

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [IsCharP K 0] in
theorem oppUnique (S : Config K) (A : Chart K) {i j k : V}
    (h : A.Opp (S.pt i) (S.pt j)) (g : A.Opp (S.pt i) (S.pt k)) : j=k := by
  unfold Chart.Opp at *
  exact S.inj (A.unique (by grind) (by grind))

theorem fibreEnd (S : Config K) (A : Chart K) {p : V × V} (hp : EndPair S A p)
    {i : V} (m : A.On (S.pt i))
    (r : realPart (A.coord (S.pt p.1))=realPart (A.coord (S.pt i))) : i=p.1 ∨ i=p.2 := by
  by_cases eq : A.coord (S.pt p.1)=A.coord (S.pt i)
  · exact .inl (chartInj S A eq).symm
  have h := ((hZero S A p.1).mpr hp.2.2.1).trans ((hZero S A i).mpr m).symm
  exact .inr (oppUnique S A (i:=p.1) (j:=i) (squareFibres r h eq) hp.2.1)

theorem linksStay (S : Config K) (A : Chart K) {p : V × V} (hp : EndPair S A p)
    {i j : V} (h : link S p.1 p.2 i j) (m : A.On (S.pt i)) : A.On (S.pt j) := by
  have z := projected S A hp h
  dsimp only at z
  rw [(hZero S A i).mpr m] at z
  apply (hZero S A j).mp
  have nz : realPart (A.coord (S.pt p.1)) ≠ realPart (A.coord (S.pt i)) := by
    intro eq
    obtain ⟨r,u,v⟩ := h
    exact (fibreEnd S A hp m eq).elim ((S.spec _ _ _ _).mp u).1.2.1 ((S.spec _ _ _ _).mp v).1.2.1
  grind

theorem outsideOpp (S : Config K) (A : Chart K) {p q : V × V} (hp : EndPair S A p)
    (hq : EndPair S A q) (ne : p ≠ q) {i j : V} (out : ¬A.On (S.pt i))
    (h : link S p.1 p.2 i j) (g : link S q.1 q.2 i j) : A.Opp (S.pt i) (S.pt j) := by
  have x := projected S A hp h
  have y := projected S A hq g
  dsimp only at x y
  have n : realPart (A.coord (S.pt p.1)) ≠ realPart (A.coord (S.pt q.1)) := by
    intro t
    have d := disjointOpp S A hp.1 hq.1 ne hp.2.1 hq.2.1
    exact (fibreEnd S A hp hq.2.2.1 t).elim (Ne.symm d.1) (Ne.symm d.2.2.1)
  have nz : height (A.coord (S.pt i)) ≠ 0 := fun t => out ((hZero _ _ _).mp t)
  have eq : height (A.coord (S.pt i))=height (A.coord (S.pt j)) := by grind
  have r : realPart (A.coord (S.pt i))=realPart (A.coord (S.pt j)) := by grind
  obtain ⟨_,u,_⟩ := h
  exact squareFibres r eq (fun e => ((S.spec _ _ _ _).mp u).1.1 (chartInj S A e))

theorem sizeStep (P : V → Prop) (i : V) (xs : List V) :
    size P (i::xs) = (if P i then 1 else 0)+size P xs := by
  by_cases m : P i <;> simp [size,m,Nat.add_comm]

theorem sizeOne (P : V → Prop) (xs : List V) (n : xs.Nodup)
    (u : ∀ i, ∀ j, P i → P j → i=j) : size P xs ≤ 1 := by
  let ys := xs.filter (fun i => decide (P i))
  have ny := n.filter (fun i => decide (P i))
  have z (i : V) (m : i ∈ ys) : P i := of_decide_eq_true (List.mem_filter.mp m).2
  change ys.Nodup at ny
  change ys.length ≤ 1
  match ys with
  | [] | [_] => simp
  | i::j::rest =>
    exact False.elim ((List.nodup_cons.mp ny).1 (by
      have := u i j (z _ (by simp)) (z _ (by simp)); simp [this]))

theorem splitSize (P Q : V → Prop) (xs : List V) :
    size P xs + size Q xs =
      size (fun i => P i ∨ Q i) xs + size (fun i => P i ∧ Q i) xs := by
  induction xs with
  | nil => simp [size]
  | cons a xs ih =>
    simp only [sizeStep]
    by_cases h : P a <;> by_cases k : Q a <;> simp only [h,k,true_or,false_or,true_and,
      false_and,if_true,if_false] <;> omega

theorem sizeRoom {P Q : V → Prop} (i : V) (h : Q i) (n : ¬P i)
    (sub : ∀ j, P j → Q j) : size P all + 1 ≤ size Q all := by
  let xs := all.filter (fun j => decide (P j))
  have m : i ∉ xs := fun u => n (of_decide_eq_true (List.mem_filter.mp u).2)
  have nd : (i::xs).Nodup := List.nodup_cons.mpr ⟨m,(List.nodup_finRange _).filter _⟩
  apply nd.length_le_of_subset
  intro j u
  refine List.mem_filter.mpr ⟨List.mem_finRange _,?_⟩
  rcases List.mem_cons.mp u with rfl|v
  · exact _root_.decide_eq_true h
  · exact _root_.decide_eq_true (sub _ (of_decide_eq_true (List.mem_filter.mp v).2))

theorem totalBound (R U : V → V → Prop) (P Q B : V → Prop) (r u b : Nat)
    (h : ∀ i, size (R i) all + size (U i) all ≤
      (if P i then r else 0)+(if Q i then u else 0)+(if B i then b else 0)) (xs : List V) :
    total (fun i => size (R i) all) xs + total (fun i => size (U i) all) xs ≤
    size P xs*r + size Q xs*u + size B xs*b := by
  induction xs with
  | nil => simp [total,size]
  | cons i xs ih =>
    have mul (p : Prop) [Decidable p] (m n : Nat) :
        ((if p then 1 else 0)+m)*n=(if p then n else 0)+m*n := by rw [Nat.add_mul]; split <;> simp
    simp only [total,sizeStep,mul]
    have := h i
    omega

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem linkProps (S : Config K) (p : V × V) :
    (∀ i j, link S p.1 p.2 i j → link S p.1 p.2 j i) ∧ (∀ i, ¬link S p.1 p.2 i i) ∧
    ∀ i j, link S p.1 p.2 i j → i ∈ others p.1 p.2 ∧ j ∈ others p.1 p.2 := by
  refine ⟨?_,?_,?_⟩
  · rintro i j ⟨r,h,k⟩; exact ⟨r,swapEdge (S.rotate h),swapEdge (S.rotate k)⟩
  · rintro i ⟨r,h,_⟩; exact ((S.spec _ _ _ _).mp h).1.1 rfl
  · rintro i j ⟨r,h,k⟩
    have a := ((S.spec _ _ _ _).mp h).1
    have b := ((S.spec _ _ _ _).mp k).1
    exact ⟨otherMem.mpr ⟨b.2.1,a.2.1⟩,otherMem.mpr ⟨b.2.2,a.2.2⟩⟩

theorem sidesSub (R : V → V → Prop) {xs ys : List V} (h : xs.Sublist ys) :
    sides R xs ≤ sides R ys := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => rw [sides]; omega
  | cons_cons i h ih =>
    rw [sides,sides]
    exact Nat.add_le_add (h.filter _).length_le ih

def cost (S : Config K) (p : V × V) := sides (link S p.1 p.2) (others p.1 p.2)
def innerSites (S : Config K) (A : Chart K) (p : V × V) (i : V) :=
  A.On (S.pt i) ∧ i ∈ others p.1 p.2

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [IsCharP K 0] in
theorem innerSize (S : Config K) (A : Chart K) {p : V × V} (hp : EndPair S A p) :
    size (innerSites S A p) all + 2 ≤ (sitesOn S A).length := by
  let P := fun i => A.On (S.pt i) ∧ i ≠ p.2
  have x := sizeRoom (P:=innerSites S A p) (Q:=P) p.1
    ⟨hp.2.2.1,Fin.ne_of_lt hp.1⟩ (by simp [innerSites,otherMem])
    (fun _ h => ⟨h.1,(otherMem.mp h.2).1⟩)
  have y := sizeRoom (P:=P) (Q:=fun i => A.On (S.pt i)) p.2 hp.2.2.2
    (by simp [P]) (fun _ h => h.1)
  change _ ≤ size (fun i => A.On (S.pt i)) all
  omega

theorem insideDegree (S : Config K) (A : Chart K) {p : V × V} (hp : EndPair S A p)
    (i : V) (m : A.On (S.pt i)) :
    size (link S p.1 p.2 i) all ≤
      if innerSites S A p i then (sitesOn S A).length-3 else 0 := by
  have v := linkProps S p
  split
  next u =>
    have := sizeRoom (P:=link S p.1 p.2 i) (Q:=innerSites S A p) i u (v.2.1 i)
      (fun j r => ⟨linksStay S A hp r m,(v.2.2 i j r).2⟩)
    have := innerSize S A hp; omega
  next u =>
    have z (j : V) : ¬link S p.1 p.2 i j := fun r => u ⟨m,(v.2.2 i j r).1⟩
    simp [size,z]

theorem sharedBudget (S : Config K) (A : Chart K) {p q : V × V}
    (hp : EndPair S A p) (hq : EndPair S A q) (ne : p ≠ q) :
    let k := (sitesOn S A).length
    2*cost S p + 2*cost S q ≤ 2*((k-2)*(k-3)) + (37-k)*(37-k) := by
  let k := (sitesOn S A).length
  let B := fun i => ¬ A.On (S.pt i)
  let R := link S p.1 p.2
  let U := link S q.1 q.2
  have len : size B all = 37-k := by
    have := sizes (fun i => A.On (S.pt i)) all
    change k + size B all = 37 at this
    omega
  have z (i : V) : size (R i) all + size (U i) all ≤
      (if innerSites S A p i then k-3 else 0)+(if innerSites S A q i then k-3 else 0)+
      (@ite Nat (B i) (Classical.propDecidable _) (37-k) 0) := by
    by_cases h : A.On (S.pt i)
    · rw [if_neg (show ¬B i from fun m => m h),Nat.add_zero]
      exact Nat.add_le_add (insideDegree S A hp i h) (insideDegree S A hq i h)
    have u := linkProps S p
    have v := linkProps S q
    have a := sizeRoom (P:=fun j => R i j ∨ U i j) (Q:=B) i h
      (fun m => m.elim (u.2.1 i) (v.2.1 i)) (by
        intro j r mj
        exact r.elim (fun t => h (linksStay S A hp (u.1 _ _ t) mj))
          (fun t => h (linksStay S A hq (v.1 _ _ t) mj)))
    have b := sizeOne (fun j => R i j ∧ U i j) all (List.nodup_finRange _) (by
      intro j l r s
      exact oppUnique S A (i:=i) (outsideOpp S A hp hq ne h r.1 r.2)
        (outsideOpp S A hp hq ne h s.1 s.2))
    rw [splitSize,if_pos (show B i from h)]
    omega
  have v := totalBound R U (innerSites S A p) (innerSites S A q) B (k-3) (k-3) (37-k) z all
  have bnd (t : V × V) :
      2*cost S t ≤ total (fun i => size (link S t.1 t.2 i) all) all := by
    rw [handshake _ (linkProps S t).1 (linkProps S t).2.1]
    exact Nat.mul_le_mul_left _ (sidesSub _ (List.erase_sublist.trans List.erase_sublist))
  have b1 := innerSize S A hp
  have b2 := innerSize S A hq
  have m1 := Nat.mul_le_mul_right (k-3) (show size (innerSites S A p) all ≤ k-2 by unfold k; omega)
  have m2 := Nat.mul_le_mul_right (k-3) (show size (innerSites S A q) all ≤ k-2 by unfold k; omega)
  rw [len] at v
  have := bnd p; have := bnd q
  unfold R U at v
  change _ ≤ 2*((k-2)*(k-3)) + (37-k)*(37-k)
  omega

theorem singleLarge (S : Config K) (bad : S.Counter) (A : Chart K) (big : 17 ≤ (sitesOn S A).length)
    {p q : V × V} (hp : EndPair S A p) (hq : EndPair S A q)
    (a : 228 ≤ cost S p) (b : 228 ≤ cost S q) : p=q := by
  by_cases eq : p=q
  · exact eq
  have v := sharedBudget S A hp hq eq
  dsimp only at v
  have := curveCap20 S bad A
  have check : ∀ i : Fin 21, 17 ≤ i.val →
      2*((i.val-2)*(i.val-3))+(37-i.val)*(37-i.val) ≤ 901 := by decide
  have bound := check ⟨_,by omega⟩ big
  change 2*(((sitesOn S A).length-2)*((sitesOn S A).length-3))+
    (37-(sitesOn S A).length)*(37-(sitesOn S A).length) ≤ 901 at bound
  omega

theorem degreeAt (t : Nat) (R : V → V → Prop) (sym : ∀ i j, R i j → R j i)
    (irr : ∀ i, ¬ R i i) (xs : List V) (l : xs.length=35) (big : 35*t < 2*sides R xs) :
    ∃ i ∈ xs, t+1 ≤ size (R i) xs := by
  apply Classical.byContradiction
  intro no
  have bound (ys : List V) (sub : ys ⊆ xs) :
      total (fun i => size (R i) xs) ys ≤ ys.length*t := by
    induction ys with
    | nil => simp [total]
    | cons a ys ih =>
      have u := ih (fun i m => sub (by simp [m]))
      have n : ¬t+1 ≤ size (R a) xs := fun h => no ⟨a,sub (by simp),h⟩
      rw [total,List.length_cons,Nat.add_mul,Nat.one_mul]; omega
  have := bound xs (fun _ m => m)
  rw [handshake R sym irr,l] at this; rw [Nat.mul_comm] at this; omega

theorem chartAt (S : Config K) (root : ∀ z : K, 0 < z → ∃ w, w*w=z)
    {c e : V} (lt : c < e) (threshold : Nat) (low : 2 ≤ threshold) (big : 35*threshold < 2*cost S (c,e)) :
    ∃ A : Chart K, threshold+4 ≤ (sitesOn S A).length ∧ EndPair S A (c,e) := by
  have ne := Fin.ne_of_lt lt
  have sym (i j : V) : link S c e i j → link S c e j i := by
    rintro ⟨r,h,k⟩
    exact ⟨r,swapEdge (S.rotate h),swapEdge (S.rotate k)⟩
  have irr (i : V) : ¬link S c e i i := by
    rintro ⟨r,h,_⟩; exact ((S.spec _ _ _ _).mp h).1.1 rfl
  obtain ⟨a,ma,deg⟩ := degreeAt threshold _ sym irr _ (otherLen ne) big
  let ys := (others c e).filter (fun j => decide (link S c e a j))
  change threshold+1 ≤ ys.length at deg
  have ny : ys.Nodup := ((nd c).erase e).filter _
  have memY (j : V) (m : j ∈ ys) : j ∈ others c e ∧ link S c e a j :=
    ⟨(List.mem_filter.mp m).1,of_decide_eq_true (List.mem_filter.mp m).2⟩
  obtain ⟨T,s,sim,tc,te,gen,u,v,eqT,nz⟩ := normalizeExplicit _ _ (S.sep c e ne)
  let p := fun i => T (S.pt i)
  have g (i j k : V) (a : i ≠ j) (b : i ≠ k) (d : j ≠ k) :=
    gen _ _ _ (S.general i j k a b d)
  have y (i : V) (m : i ∈ others c e) : (p i).2 ≠ 0 := by
    obtain ⟨h,k⟩ := otherMem.mp m
    have n := g c e i ne (Ne.symm k) (Ne.symm h)
    rw [tc,te] at n
    simp only [noncol] at n
    unfold p; grind
  obtain ⟨b,mb,xb⟩ := away p g ys ny (by omega)
  let L := ((p b).1*(p b).1-(p b).2*(p b).2-1)/((p b).1*(p b).2)
  have hb : locus L (p b) := by have := y b (memY b mb).1; unfold locus L; grind
  have ha : locus L (p a) := transfer (locusNZ (y b (memY b mb).1) hb) hb
    (linkEq S ne sim tc te (memY b mb).2).symm
  have hy (j : V) (m : j ∈ ys) : locus L (p j) :=
    transfer (locusNZ (y a ma) ha) ha (linkEq S ne sim tc te (memY j m).2)
  obtain ⟨U,r,su,hu,t,w,eqU,eqR⟩ := toRectExplicit L root
  obtain ⟨A,hA⟩ := composeChart u v t w (S.pt e) nz (eqR ▸ su.1)
  rw [← eqT,← eqU] at hA
  have xx (i : V) : A.X (S.pt i)=(U (p i)).1 := congrArg Prod.fst (hA (S.pt i))
  have yy (i : V) : A.Y (S.pt i)=(U (p i)).2 := congrArg Prod.snd (hA (S.pt i))
  have on (i : V) (h : locus L (p i)) : A.On (S.pt i) := by
    unfold Chart.On; rw [xx,yy]; exact hu _ h
  have hc := on c (by simp only [p,tc,locus]; grind)
  have he := on e (by simp only [p,te,locus]; grind)
  refine ⟨A,?_,lt,?_,hc,he⟩
  · let Q := fun i => locus L (p i)
    let zs := (others c e).filter (fun i => decide (Q i))
    have sub : (a::ys) ⊆ zs := by
      intro i m
      apply List.mem_filter.mpr
      rcases List.mem_cons.mp m with rfl|u
      · exact ⟨ma,_root_.decide_eq_true ha⟩
      · exact ⟨(memY i u).1,_root_.decide_eq_true (hy i u)⟩
    have ndy : (a::ys).Nodup := List.nodup_cons.mpr ⟨fun m => irr a (memY a m).2,ny⟩
    have lz : threshold+2 ≤ zs.length := by
      have u := ndy.length_le_of_subset sub
      rw [List.length_cons] at u; omega
    have n : (c::e::zs).Nodup := by
      have nc (j : V) (m : j ∈ zs) := otherMem.mp (List.mem_filter.mp m).1
      have nzs : zs.Nodup := ((nd c).erase e).filter _
      simp only [List.nodup_cons,List.mem_cons]
      exact ⟨by grind,by grind,nzs⟩
    let P := fun i => A.On (S.pt i)
    have incl : (c::e::zs) ⊆ all.filter (fun i => decide (P i)) := by
      intro i mi
      apply List.mem_filter.mpr
      refine ⟨List.mem_finRange _,_root_.decide_eq_true ?_⟩
      simp only [List.mem_cons] at mi
      rcases mi with rfl|rfl|m
      · exact hc
      · exact he
      · exact on _ (of_decide_eq_true (List.mem_filter.mp m).2)
    exact Nat.le_trans (by simp; omega : threshold+4 ≤ (c::e::zs).length) (n.length_le_of_subset incl)
  · unfold Chart.Opp
    rw [xx,xx,yy,yy]; simp only [p,tc,te,eqU,Rotate]; grind



theorem chart228 (S : Config K) (root : ∀ z : K, 0 < z → ∃ w, w*w=z)
    {c e : V} (lt : c < e) (big : 228 ≤ cost S (c,e)) :
    ∃ A : Chart K, 17 ≤ (sitesOn S A).length ∧ EndPair S A (c,e) :=
  chartAt S root lt 13 (by omega) (by omega)

theorem tripleSize (P Q R : V → Prop) (xs : List V) :
    size P xs + size Q xs + size R xs ≤ xs.length +
    size (fun i => P i ∧ Q i) xs + size (fun i => P i ∧ R i) xs +
    size (fun i => Q i ∧ R i) xs := by
  induction xs with
  | nil => simp [size]
  | cons i xs ih =>
    simp only [sizeStep,List.length_cons]
    by_cases a : P i <;> by_cases b : Q i <;> by_cases c : R i <;>
      simp only [a,b,c,true_and,false_and,if_true,if_false] <;> omega

theorem rare (S : Config K) (bad : S.Counter) {A B : Chart K}
    (l : 17 ≤ (sitesOn S A).length)
    {p q : V × V} (hp : EndPair S A p) (hq : EndPair S B q) (ne : p ≠ q)
    (a : 228 ≤ cost S p) (b : 228 ≤ cost S q) :
    size (fun i => A.On (S.pt i) ∧ B.On (S.pt i)) all ≤ 4 := by
  by_cases n : 5 ≤ size (fun i => A.On (S.pt i) ∧ B.On (S.pt i)) all
  · have eq : A.Same B := by
      apply A.coincidence B S _ ((List.nodup_finRange _).filter _) n
      intro i m; have z := (List.mem_filter.mp m).2; simp at z; exact z
    have u : EndPair S A q := ⟨hq.1,(eq.2 _ _).mpr hq.2.1,
      (eq.1 _).mpr hq.2.2.1,(eq.1 _).mpr hq.2.2.2⟩
    exact False.elim (ne (singleLarge S bad A l hp u a b))
  · omega

def highPair (S : Config K) (p : V × V) := p.1 < p.2 ∧ 228 ≤ cost S p

theorem noThree (S : Config K) (root : ∀ z : K, 0 < z → ∃ w, w*w=z)
    (bad : S.Counter) {p q r : V × V}
    (a : highPair S p) (b : highPair S q) (c : highPair S r)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) : False := by
  obtain ⟨A,u,h⟩ := chart228 S root a.1 a.2
  obtain ⟨B,v,j⟩ := chart228 S root b.1 b.2
  obtain ⟨C,w,k⟩ := chart228 S root c.1 c.2
  have x := rare S bad u h j pq a.2 b.2
  have y := rare S bad u h k pr a.2 c.2
  have z := rare S bad v j k qr b.2 c.2
  have m := tripleSize (fun i => A.On (S.pt i)) (fun i => B.On (S.pt i))
    (fun i => C.On (S.pt i)) all
  rw [all,List.length_finRange] at m
  change 17 ≤ size (fun i => A.On (S.pt i)) all at u
  change 17 ≤ size (fun i => B.On (S.pt i)) all at v
  change 17 ≤ size (fun i => C.On (S.pt i)) all at w
  unfold all at *
  omega

theorem atMostTwo (S : Config K) (root : ∀ z : K, 0 < z → ∃ w, w*w=z)
    (bad : S.Counter) (xs : List (V × V)) (n : xs.Nodup)
    (h : ∀ p ∈ xs, highPair S p) : xs.length ≤ 2 := by
  match xs with
  | [] | [_] | [_,_] => simp
  | p::q::r::rest =>
    simp at n
    exact False.elim (noThree S root bad (h p (by simp)) (h q (by simp)) (h r (by simp))
      n.1.1 n.1.2.1 n.2.1.1)
#print axioms sharedBudget
#print axioms atMostTwo
end
end Sites827.Rect
namespace Sites827.Rect
open Plane827 HullLoss827 Lean.Grind
noncomputable section
open Classical
set_option maxHeartbeats 1200000
abbrev Pair := V × V
def duos : List V → List Pair
  | [] => []
  | a::xs => xs.map (fun b => (a,b)) ++ duos xs

theorem duoMem (xs : List V) (ord : xs.Pairwise (· < ·)) (p : Pair) :
    p ∈ duos xs ↔ p.1 ∈ xs ∧ p.2 ∈ xs ∧ p.1 < p.2 := by
  obtain ⟨i,j⟩ := p
  induction xs with
  | nil => simp [duos]
  | cons a xs ih =>
    obtain ⟨u,v⟩ := List.pairwise_cons.mp ord
    simp [duos,ih v]
    grind

theorem duoND (xs : List V) (ord : xs.Pairwise (· < ·)) : (duos xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    obtain ⟨u,v⟩ := List.pairwise_cons.mp ord
    rw [duos,List.nodup_append]
    refine ⟨?_,ih v,?_⟩
    · rw [List.Nodup,List.pairwise_map]
      exact v.imp (by intro i j h; simp; exact Fin.ne_of_lt h)
    · intro p m q n eq
      obtain ⟨j,mj,rfl⟩ := List.mem_map.mp m
      subst q
      have := u _ ((duoMem xs v _).mp n).1
      exact (Fin.ne_of_lt this) rfl

theorem duoSum (xs : List V) (ord : xs.Pairwise (· < ·)) (f : Pair → Int) :
    tot (duos xs) f = tot xs (fun a => tot xs (fun b => if a<b then f (a,b) else 0)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨u,v⟩ := List.pairwise_cons.mp ord
    have e : tot xs (fun b => if a<b then f (a,b) else 0) = tot xs (fun b => f (a,b)) :=
      Fan.equalSum _ _ _ (fun b m => if_pos (u b m))
    have z : tot xs (fun i => tot (a::xs) (fun j => if i<j then f (i,j) else 0)) =
        tot xs (fun i => tot xs (fun j => if i<j then f (i,j) else 0)) := by
      apply Fan.equalSum
      intro i m
      have n : ¬ i<a := by exact fun h => (Fin.ne_of_lt (Fin.lt_trans (u i m) h)) rfl
      simp [tot,n]
    rw [duos]
    simp only [tot,List.map_append,List.sum_append,List.map_map,Function.comp_def,List.map_cons,
      List.sum_cons,Fin.lt_irrefl,if_false,Int.zero_add] at e z ih ⊢
    rw [e,ih v,z]

def pairs := duos all
theorem pairsND : pairs.Nodup := duoND _ (List.pairwise_lt_finRange _)
theorem pairMem (p : Pair) : p ∈ pairs ↔ p.1 < p.2 := by
  rw [pairs,duoMem all (List.pairwise_lt_finRange _)]
  simp [all]

theorem sidesNum (R : V → V → Prop) (xs : List V) :
    (sides R xs : Int) = num (duos xs) (fun p => R p.1 p.2) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [sides,duos]
    unfold num at *
    simp only [List.filter_append,List.filter_map,List.length_append,List.length_map,Function.comp_def,
      Int.natCast_add]
    rw [ih]

variable {K : Type} [Field K] [IsCharP K 0]
def incident (S : Config K) (p q : Pair) := link S p.1 p.2 q.1 q.2
theorem costNum (S : Config K) (p : Pair) : (cost S p : Int) = num pairs (incident S p) := by
  have ord : (others p.1 p.2).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange _).sublist (List.erase_sublist.trans List.erase_sublist)
  rw [cost,sidesNum]
  unfold num
  have e (q : Pair) : q ∈ (duos (others p.1 p.2)).filter (testP (incident S p)) ↔
      q ∈ pairs.filter (testP (incident S p)) := by
    simp only [List.mem_filter,duoMem _ ord,pairMem,testP,decide_eq_true_eq]
    exact ⟨fun h => ⟨h.1.2.2,h.2⟩,fun h => ⟨⟨((linkProps S p).2.2 _ _ h.2).1,
      ((linkProps S p).2.2 _ _ h.2).2,h.1⟩,h.2⟩⟩
  exact congrArg Int.ofNat (Nat.le_antisymm
    (List.Nodup.length_le_of_subset ((duoND _ ord).filter _) (fun q => (e q).mp))
    (List.Nodup.length_le_of_subset (pairsND.filter _) (fun q => (e q).mpr)))

theorem sideMultiplicity (S : Config K) (q : Pair) :
    S.mult q.1 q.2 = num pairs (fun p => incident S p q) := by
  let ps := pairs.filter (testP (fun p => incident S p q))
  let rs := S.palette.filter (testP (fun r => S.degree q.1 r q.2 = 2))
  let g := fun p : Pair => S.rad q.1 q.2 p.1
  have pm (p : Pair) : p ∈ ps ↔ p.1<p.2 ∧ incident S p q := by
    simp [ps,testP,pairMem]
  have rm (r : K) : r ∈ rs ↔ r ∈ S.palette ∧ S.degree q.1 r q.2 = 2 := by simp [rs,testP]
  have facts (p : Pair) (m : p ∈ ps) :
      p.1<p.2 ∧ S.tri q.1 q.2 p.1 (g p) ∧ S.tri q.1 q.2 p.2 (g p) := by
    obtain ⟨l,r,h,k⟩ := (pm p).mp m
    unfold g
    rw [((S.spec _ _ _ _).mp h).2]
    exact ⟨l,h,k⟩
  have nx : ps.Nodup := pairsND.filter _
  have ny : rs.Nodup := (S.paletteSpec q.1 q.2 q.1).1.filter _
  have ng : (ps.map g).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ nx
    intro p t a b ne eq
    obtain ⟨l,h,k⟩ := facts p a
    obtain ⟨v,u,w⟩ := facts t b
    rw [← eq] at u w
    have d := S.sep _ _ ((S.spec _ _ _ _).mp h).1.1
    have aux (i : V) (m : S.tri q.1 q.2 i (g p)) : i=p.1 ∨ i=p.2 := by
      rcases degreeTwo S.four d h k m with e|e|e
      · exact False.elim (Fin.ne_of_lt l (S.inj e))
      · exact .inl (S.inj e).symm
      · exact .inr (S.inj e).symm
    have := aux _ u; have := aux _ w
    grind
  have sub : ps.map g ⊆ rs := by
    intro r m
    obtain ⟨p,h,rfl⟩ := List.mem_map.mp m
    obtain ⟨l,u,v⟩ := facts p h
    exact (rm _).mpr ⟨(S.paletteSpec _ _ p.1).2,(S.two _ _ _).mpr ⟨_,_,Fin.ne_of_lt l,u,v⟩⟩
  have rev : rs ⊆ ps.map g := by
    intro r m
    obtain ⟨i,j,n,u,v⟩ := (S.two _ _ _).mp ((rm _).mp m).2
    by_cases h : i<j
    · exact List.mem_map.mpr ⟨(i,j),(pm _).mpr ⟨h,r,u,v⟩,((S.spec _ _ _ _).mp u).2⟩
    · have l : j<i := by grind
      exact List.mem_map.mpr ⟨(j,i),(pm _).mpr ⟨l,r,v,u⟩,((S.spec _ _ _ _).mp v).2⟩
  have z := Nat.le_antisymm (ny.length_le_of_subset rev) (ng.length_le_of_subset sub)
  rw [List.length_map] at z
  exact congrArg Int.ofNat z

theorem globalCount (S : Config K) :
    S.collisionCount = tot pairs (fun p => (cost S p : Int)) := by
  have e : S.collisionCount=tot pairs (fun q => S.mult q.1 q.2) :=
    (duoSum all (List.pairwise_lt_finRange _) (fun q => S.mult q.1 q.2)).symm
  rw [e]
  simp only [sideMultiplicity,costNum,numTot]
  exact exchange pairs pairs (fun q p => if incident S p q then 1 else 0)

def active (S : Config K) := pairs.filter (fun p => decide (0 < cost S p))
def exceptional (S : Config K) := pairs.filter (fun p => decide (228 ≤ cost S p))

theorem globalUpper (S : Config K) :
    S.collisionCount ≤ 227*(active S).length + 62*(exceptional S).length
    ∨ ∃ p ∈ pairs, 289 < cost S p := by
  by_cases ex : ∃ p ∈ pairs, 289 < cost S p
  · exact .inr ex
  left
  rw [globalCount]
  have b (xs : List Pair) (sub : xs ⊆ pairs) :
      tot xs (fun p => (cost S p : Int)) ≤
      227*((xs.filter (fun p => decide (0 < cost S p))).length:Int) +
      62*((xs.filter (fun p => decide (228 ≤ cost S p))).length:Int) := by
    induction xs with
    | nil => simp [tot]
    | cons a xs ih =>
      have u := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      have v : ¬289 < cost S a := fun h => ex ⟨_,sub List.mem_cons_self,h⟩
      by_cases h : 0 < cost S a <;> by_cases q : 228 ≤ cost S a <;>
        simp only [tot,List.map_cons,List.sum_cons,List.filter_cons,decide_eq_true_eq,
          h,q,if_true,if_false,List.length_cons] at u ⊢ <;> omega
  exact b pairs (fun _ m => m)

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem spreadGlobal (S : Config K) (root : ∀ z : K, 0 < z → ∃ w, w*w=z)
    (bad : S.Counter) :
    (exceptional S).length ≤ 2 ∧ S.collisionCount ≤ 227*(active S).length+124 ∧
    23 ≤ (active S).length := by
  have x : (exceptional S).length ≤ 2 := by
    apply atMostTwo S root bad _ (pairsND.filter _)
    intro p m
    obtain ⟨a,b⟩ := List.mem_filter.mp m
    exact ⟨(pairMem p).mp a,of_decide_eq_true b⟩
  rcases globalUpper S with h|⟨p,m,u⟩
  · have := S.necessaryPeak bad
    exact ⟨x,by omega,by omega⟩
  · have := cap289 S root bad p.1 p.2 (Fin.ne_of_lt ((pairMem p).mp m))
    unfold cost at u; omega
#print axioms globalCount
#print axioms spreadGlobal
end
end Sites827.Rect
namespace Sites827.Rect
open Plane827 HullLoss827 Lean.Grind
noncomputable section
open Classical
set_option maxHeartbeats 1400000
variable {K : Type} [Field K] [IsCharP K 0]
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

def group (S : Config K) (A : Chart K) := pairs.filter (testP (EndPair S A))

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [IsCharP K 0] in
theorem inGroup (S : Config K) (A : Chart K) (p : Pair) : p ∈ group S A ↔ EndPair S A p := by
  simp only [group,List.mem_filter,pairMem,testP,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨h.1,h⟩⟩

def orientPair (p : Pair) : Pair := if p.1<p.2 then p else (p.2,p.1)

theorem orientND (ps : List Pair) (n : (ends ps).Nodup) : (ps.map orientPair).Nodup := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    simp only [ends,List.nodup_cons,List.mem_cons] at n
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih n.2.2⟩
    intro m
    obtain ⟨⟨c,d⟩,mc,e⟩ := List.mem_map.mp m
    obtain ⟨x,y,_⟩ := endsBoth n.2.2 mc
    simp only [orientPair] at e
    simp only at x y
    split at e <;> split at e <;> grind

theorem manyPairs (S : Config K) (bad : S.Counter) (A : Chart K) :
    (sitesOn S A).length ≤ 10+(group S A).length := by
  have onC (i : V) (m : i ∈ sitesOn S A) : A.On (S.pt i) :=
    of_decide_eq_true (List.mem_filter.mp m).2
  obtain ⟨ps,h,n,_⟩ := antipodal10 S bad A (sitesOn S A) ((List.nodup_finRange _).filter _) onC
  have sub : ps.map orientPair ⊆ group S A := by
    intro p m
    obtain ⟨⟨i,j⟩,u,rfl⟩ := List.mem_map.mp m
    obtain ⟨a,b,d⟩ := endsBoth h.1 u
    have x := onC i (h.2.1 a)
    have y := onC j (h.2.1 b)
    have z := h.2.2 _ u
    apply (inGroup _ _ _).mpr
    simp only [orientPair]
    split
    next t => exact ⟨t,z,x,y⟩
    next t =>
      simp only at d
      refine ⟨show j<i by grind,?_,y,x⟩
      simp only [Chart.Opp] at z ⊢; grind
  have l := (orientND _ h.1).length_le_of_subset sub
  rw [List.length_map] at l; omega

def deg (S : Config K) (p : Pair) (i : V) := size (link S p.1 p.2 i) all

theorem exterior (S : Config K) (A : Chart K) (i : V) (out : ¬A.On (S.pt i))
    (ps : List Pair) (nn : 0 < ps.length) (n : ps.Nodup) (h : ∀ p ∈ ps, EndPair S A p) :
    tot ps (fun p => (deg S p i:Int)) ≤ (35-((sitesOn S A).length:Int)) + ps.length := by
  let R := fun p : Pair => link S p.1 p.2 i
  let any := fun (qs : List Pair) j => ∃ p ∈ qs, R p j
  have aux (qs : List Pair) (nd : qs.Nodup) (m : qs ⊆ ps) :
      tot qs (fun p => (deg S p i:Int)) ≤ (size (any qs) all:Int) + (qs.length-1 : Nat) := by
    induction qs with
    | nil => simp [tot]
    | cons p qs ih =>
      obtain ⟨no,nq⟩ := List.nodup_cons.mp nd
      have sub : qs ⊆ ps := fun _ a => m (List.mem_cons_of_mem _ a)
      have u := ih nq sub
      have hp := h p (m List.mem_cons_self)
      have incl : size (fun j => R p j ∨ any qs j) all ≤ size (any (p::qs)) all := by
        apply subSize; intro j _ r
        rcases r with r|⟨q,mq,v⟩
        · exact ⟨p,List.mem_cons_self,r⟩
        · exact ⟨q,List.mem_cons_of_mem _ mq,v⟩
      have common (j : V) (a : R p j ∧ any qs j) : A.Opp (S.pt i) (S.pt j) := by
        obtain ⟨r,q,mq,v⟩ := a
        exact outsideOpp S A hp (h q (sub mq)) (fun e => no (e.symm ▸ mq)) out r v
      have one := sizeOne _ all (List.nodup_finRange _)
        (fun j k a b => oppUnique S A (i:=i) (common j a) (common k b))
      have first : qs.length=0 → size (fun j => R p j ∧ any qs j) all=0 := by
        intro eq; have := List.eq_nil_of_length_eq_zero eq; subst qs; simp [size,any]
      have := splitSize (R p) (any qs) all
      have eq : deg S p i=size (R p) all := rfl
      simp only [tot,List.map_cons,List.sum_cons,List.length_cons] at u ⊢
      omega
  have sub : size (any ps) all + 1 ≤ size (fun j => ¬ A.On (S.pt j)) all := by
    apply sizeRoom i out
    · rintro ⟨p,_,r⟩; exact (linkProps S p).2.1 i r
    rintro j ⟨p,m,r⟩ a
    exact out (linksStay S A (h _ m) ((linkProps S p).1 _ _ r) a)
  have z := sizes (fun j => A.On (S.pt j)) all
  change (sitesOn S A).length + _ = 37 at z
  have := aux ps n (fun _ m => m)
  omega

theorem addTotals {α : Type} (xs : List α) (f g : α → Int) :
    tot xs (fun x => f x + g x)=tot xs f + tot xs g := by
  simpa using linearSum xs f g 1 1

theorem fixedTot {α : Type} (xs : List α) (c : Int) :
    tot xs (fun _ => c)=(xs.length:Int)*c := by
  induction xs with
  | nil => simp [tot]
  | cons a xs ih => simp only [tot,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,
      Int.natCast_one,Int.add_mul,Int.one_mul] at ih ⊢; omega

theorem ifTot (P : V → Prop) (c : Int) :
    tot all (fun i => if P i then c else 0)=(size P all:Int)*c := by
  have eq := scale all (fun i => if P i then 1 else 0) c
  rw [← numTot] at eq
  rw [Int.mul_comm]
  change _ = c*num all P
  rw [← eq]
  apply Fan.equalSum
  intro i _
  split <;> simp

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem degreeSum (S : Config K) (p : Pair) : 2*(cost S p:Int) ≤
    tot all (fun i => (deg S p i:Int)) := by
  have eq (xs : List V) : tot xs (fun i => (deg S p i:Int)) =
      (total (fun i => deg S p i) xs:Int) := by
    induction xs <;> simp_all [tot,total]
  have z := handshake _ (linkProps S p).1 (linkProps S p).2.1 all
  have a : cost S p ≤ sides (link S p.1 p.2) all :=
    sidesSub _ (List.erase_sublist.trans List.erase_sublist)
  rw [eq]; unfold deg; omega

theorem groupBudget (S : Config K) (A : Chart K) (ps : List Pair) (nn : 0 < ps.length) (n : ps.Nodup)
    (h : ∀ p ∈ ps, EndPair S A p) (l : 3 ≤ (sitesOn S A).length) :
    let k : Int := (sitesOn S A).length
    2*tot ps (fun p => (cost S p:Int)) ≤
      ps.length*((k-2)*(k-3))+(37-k)*(35-k+ps.length) := by
  let k : Int := (sitesOn S A).length
  let inside := fun (i : V) p => if innerSites S A p i then k-3 else 0
  let outside := fun i => ¬ A.On (S.pt i)
  let ext := fun i => @ite Int (outside i) (Classical.propDecidable _) (35-k+ps.length) 0
  let f := fun i p => (deg S p i:Int)
  have bySite : tot all (fun i => tot ps (f i)) ≤
      tot all (fun i => tot ps (inside i) + ext i) := by
    apply mono
    intro i _
    by_cases v : A.On (S.pt i)
    · have z : ext i=0 := if_neg (show ¬outside i from fun r => r v)
      rw [z,Int.add_zero]
      apply mono
      intro p m
      have u := insideDegree S A (h p m) i v
      change deg S p i ≤ _ at u
      unfold f inside k
      split at u <;> simp_all only [if_pos] <;> omega
    · have z : ext i=35-k+ps.length := if_pos (show outside i from v)
      have zero : tot ps (inside i)=0 := by
        have eq : tot ps (inside i) = tot ps (fun _ => 0) := by
          apply Fan.equalSum
          intro p _
          exact if_neg (show ¬innerSites S A p i from fun r => v r.1)
        rw [eq,fixedTot]; simp
      rw [zero,Int.zero_add,z]
      exact exterior S A i v _ nn n h
  have inner : tot ps (fun p => tot all (fun i => inside i p)) ≤
      (ps.length:Int)*((k-2)*(k-3)) := by
    rw [← fixedTot]
    apply mono
    intro p m
    unfold inside
    rw [ifTot]
    have := innerSize S A (h p m)
    unfold k
    exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have outer : tot all ext = (37-k)*(35-k+ps.length) := by
    unfold ext
    rw [ifTot]
    have u := sizes (fun i => A.On (S.pt i)) all
    change (sitesOn S A).length + size outside all = 37 at u
    have e : (size outside all:Int)=37-k := by unfold k; omega
    rw [e]
  have lower := mono ps _ _ (fun p _ => degreeSum S p)
  rw [scale] at lower
  rw [addTotals,exchange all ps f,exchange all ps inside,outer] at bySite
  exact Int.le_trans lower (Int.le_trans bySite (Int.add_le_add_right inner _))

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem groupActive (S : Config K) (A : Chart K) (l : 15 ≤ (sitesOn S A).length) :
    group S A ⊆ active S := by
  intro p m
  have hp := (inGroup S A p).mp m
  have onSite (i : V) (a : A.On (S.pt i)) : i ∈ sitesOn S A :=
    List.mem_filter.mpr ⟨List.mem_finRange _,_root_.decide_eq_true a⟩
  have z := oppositeSides S A (sitesOn S A) ((List.nodup_finRange _).filter _)
    (fun _ u => of_decide_eq_true (List.mem_filter.mp u).2)
    (onSite _ hp.2.2.1) (onSite _ hp.2.2.2) hp.2.1
  have := Nat.le_trans (Nat.mul_le_mul (show 13 ≤ (sitesOn S A).length-2 by omega)
    (show 12 ≤ (sitesOn S A).length-3 by omega)) z
  exact List.mem_filter.mpr ⟨(pairMem p).mpr hp.1,_root_.decide_eq_true (by unfold cost; omega)⟩

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [IsCharP K 0] in
theorem endsUnique (S : Config K) (A : Chart K) (xs : List Pair) (n : xs.Nodup)
    (h : ∀ p ∈ xs, EndPair S A p) : (ends xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons p xs ih =>
    obtain ⟨a,b⟩ := p
    have u := h (a,b) List.mem_cons_self
    obtain ⟨m,d⟩ := List.nodup_cons.mp n
    have r (q : Pair) (v : q ∈ xs) := h q (List.mem_cons_of_mem _ v)
    have away (i : V) (v : i ∈ ends xs) : a ≠ i ∧ b ≠ i := by
      obtain ⟨⟨j,k⟩,mj,e⟩ := endsMem v
      have t := r (j,k) mj
      have dis := disjointOpp S A u.1 t.1 (by intro eq; rw [eq] at m; exact m mj)
        u.2.1 t.2.1
      simp only at e; grind
    simp only [ends,List.nodup_cons,List.mem_cons]
    exact ⟨fun f => f.elim (Fin.ne_of_lt u.1) (fun k => (away a k).1 rfl),
      fun k => (away b k).2 rfl,ih d r⟩

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [IsCharP K 0] in
theorem sharedPairs (S : Config K) (A B : Chart K) (diff : ¬A.Same B)
    (xs : List Pair) (n : xs.Nodup) (a : xs ⊆ group S A) (b : xs ⊆ group S B) :
    xs.length ≤ 2 := by
  have endOn (C : Chart K) (h : xs ⊆ group S C) (i : V) (m : i ∈ ends xs) : C.On (S.pt i) := by
    obtain ⟨p,v,e⟩ := endsMem m
    have t := (inGroup S C p).mp (h v)
    rcases e with rfl|rfl
    · exact t.2.2.1
    · exact t.2.2.2
  have nd := endsUnique S A xs n (fun p m => (inGroup _ _ _).mp (a m))
  by_cases big : 5 ≤ (ends xs).length
  · exact False.elim (diff (A.coincidence B S _ nd big (fun i m => ⟨endOn _ a i m,endOn _ b i m⟩)))
  · rw [endsLen] at big; omega

def mass (S : Config K) (ps : List Pair) := tot ps (fun p => (cost S p:Int))

theorem saveGroup (S : Config K) (bad : S.Counter) (A : Chart K) (xs : List Pair)
    (nd : xs.Nodup) (h : xs ⊆ group S A) (low : 15 ≤ (sitesOn S A).length)
    (many : (sitesOn S A).length ≤ 12+xs.length) :
    ((sitesOn S A).length ≤ 10+xs.length → 2*mass S xs + 715 ≤ 420*xs.length) ∧
    (16 ≤ (sitesOn S A).length → (sitesOn S A).length ≤ 10+xs.length →
       2*mass S xs + 1055 ≤ 454*xs.length) ∧
    (16 ≤ (sitesOn S A).length → 2*mass S xs + 605 ≤ 454*xs.length) := by
  have upper := curveCap20 S bad A
  have t := groupBudget S A xs (by omega) nd (fun p m => (inGroup S A p).mp (h m)) (by omega)
  dsimp only at t; unfold mass
  generalize he : (sitesOn S A).length = k at *
  have v : k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 := by omega
  rcases v with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

section
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [IsCharP K 0]
theorem peel (S : Config K) (xs ys : List Pair) (nx : xs.Nodup) (ny : ys.Nodup)
    (sub : ys ⊆ xs) :
    ∃ zs : List Pair, zs.Nodup ∧ (∀ p, p ∈ zs ↔ p ∈ xs ∧ p ∉ ys) ∧
      xs.length = ys.length + zs.length ∧ mass S xs = mass S ys + mass S zs := by
  induction ys generalizing xs with
  | nil => exact ⟨xs,nx,by simp [mass,tot]⟩
  | cons a ys ih =>
    obtain ⟨no,n⟩ := List.nodup_cons.mp ny
    have m := sub (List.mem_cons_self (a:=a))
    have s : ys ⊆ xs.erase a := fun i mi => nx.mem_erase_iff.mpr
      ⟨fun e => no (e ▸ mi),sub (List.mem_cons_of_mem _ mi)⟩
    obtain ⟨zs,nz,h,l,t⟩ := ih _ (nx.erase _) n s
    have rem := List.perm_cons_erase m
    have w : mass S xs = (cost S a:Int)+mass S (xs.erase a) := by
      unfold mass; rw [Config.permSum _ _ _ rem]; rfl
    refine ⟨zs,nz,?_,?_,?_⟩
    · intro p; rw [h,nx.mem_erase_iff,List.mem_cons]; grind
    · have := rem.length_eq; simp at this ⊢; omega
    · change mass S xs = ((cost S a:Int)+mass S ys)+mass S zs
      omega

theorem boundedMass (S : Config K) (xs : List Pair) (c : Nat)
    (h : ∀ p ∈ xs, cost S p ≤ c) : mass S xs ≤ (c:Int)*xs.length := by
  have z := mono xs (fun p => (cost S p:Int)) (fun _ => (c:Int))
    (fun p m => Int.ofNat_le.mpr (h p m))
  rw [fixedTot,Int.mul_comm] at z; exact z
end

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem activeMass (S : Config K) : S.collisionCount=mass S (active S) := by
  rw [globalCount]
  unfold active mass
  generalize pairs = xs
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    by_cases h : 0 < cost S p
    · simp [tot,h] at ih ⊢; exact ih
    · have z : cost S p=0 := by omega
      simp [tot,z] at ih ⊢; exact ih

theorem restBound (S : Config K) (root : ∀ z : K, 0 < z → ∃ w, w*w=z)
    (bad : S.Counter) (xs : List Pair) (n : xs.Nodup) (s : xs ⊆ pairs) :
    mass S xs ≤ 227*xs.length+124 := by
  let ys := xs.filter (fun p => decide (228 ≤ cost S p))
  have ny : ys.Nodup := n.filter _
  have sub : ys ⊆ xs := fun _ h => (List.mem_filter.mp h).1
  have cap (p : Pair) (m : p ∈ xs) := cap289 S root bad _ _ (Fin.ne_of_lt ((pairMem p).mp (s m)))
  have l := atMostTwo S root bad ys ny (fun p m =>
    ⟨(pairMem p).mp (s (sub m)),of_decide_eq_true (List.mem_filter.mp m).2⟩)
  obtain ⟨zs,_,h,u,v⟩ := peel S xs ys n ny sub
  have a := boundedMass S ys 289 (fun p m => cap p (sub m))
  have b := boundedMass S zs 227 (by
    intro p m
    obtain ⟨i,j⟩ := (h p).mp m
    have z : ¬228 ≤ cost S p := fun e => j (List.mem_filter.mpr ⟨i,_root_.decide_eq_true e⟩)
    omega)
  omega

theorem active27 (S : Config K) (root : ∀ z : K, 0 < z → ∃ w, w*w=z)
    (bad : S.Counter) : 27 ≤ (active S).length := by
  have n : (active S).Nodup := pairsND.filter _
  have sub : active S ⊆ pairs := fun _ m => (List.mem_filter.mp m).1
  have low := S.necessaryPeak bad
  rw [activeMass] at low
  by_cases big : ∃ p ∈ active S, 211 ≤ cost S p
  · obtain ⟨p,m,b⟩ := big
    obtain ⟨A,u,_⟩ := chartAt S root ((pairMem p).mp (sub m)) 12 (by omega) (Nat.lt_of_lt_of_le
      (show 35*12 < 2*211 by omega) (Nat.mul_le_mul_left 2 b))
    change 16 ≤ (sitesOn S A).length at u
    have na : (group S A).Nodup := pairsND.filter _
    have a := manyPairs S bad A
    have save := saveGroup S bad A _ na (fun _ m => m) (by omega) (by omega)
    obtain ⟨ys,ny,h,l,t⟩ := peel S _ _ n na (groupActive S A (by omega))
    by_cases next : ∃ q ∈ ys, 211 ≤ cost S q
    · obtain ⟨q,mq,bq⟩ := next
      obtain ⟨i,j⟩ := (h q).mp mq
      obtain ⟨B,v,hq⟩ := chartAt S root ((pairMem q).mp (sub i)) 12 (by omega)
        (Nat.lt_of_lt_of_le (show 35*12 < 2*211 by omega) (Nat.mul_le_mul_left 2 bq))
      change 16 ≤ (sitesOn S B).length at v
      have diff : ¬A.Same B := by
        intro eq
        exact j ((inGroup S A q).mpr ⟨hq.1,(eq.2 _ _).mpr hq.2.1,
          (eq.1 _).mpr hq.2.2.1,(eq.1 _).mpr hq.2.2.2⟩)
      let common := (group S B).filter (fun p => decide (p ∈ group S A))
      have nb : (group S B).Nodup := pairsND.filter _
      have nc : common.Nodup := nb.filter _
      have inc : common ⊆ group S B := fun _ m => (List.mem_filter.mp m).1
      have few := sharedPairs S A B diff common nc
        (fun _ m => of_decide_eq_true (List.mem_filter.mp m).2) inc
      obtain ⟨ds,nd,d,ld,_⟩ := peel S _ _ nb nc inc
      have ma := manyPairs S bad B
      have z := (saveGroup S bad B ds nd (fun p m => ((d p).mp m).1) (by omega) (by omega)).2.2 v
      have dsSub : ds ⊆ ys := by
        intro r mr
        obtain ⟨mb,mc⟩ := (d r).mp mr
        exact (h r).mpr ⟨groupActive S B (by omega) mb,
          fun mem => mc (List.mem_filter.mpr ⟨mb,_root_.decide_eq_true mem⟩)⟩
      obtain ⟨rs,nr,r,lr,tr⟩ := peel S _ _ ny nd dsSub
      have := restBound S root bad rs nr (fun p m => sub (((h p).mp ((r p).mp m).1).1))
      have := save.2.1 u a
      omega
    · have z := boundedMass S ys 210 (by
        intro p m
        have no : ¬211 ≤ cost S p := fun e => next ⟨p,m,e⟩
        omega)
      have := save.1 a
      omega
  · by_cases med : ∃ p ∈ active S, 193 ≤ cost S p
    · obtain ⟨p,m,b⟩ := med
      obtain ⟨A,u,_⟩ := chartAt S root ((pairMem p).mp (sub m)) 11 (by omega)
        (Nat.lt_of_lt_of_le (show 35*11 < 2*193 by omega) (Nat.mul_le_mul_left 2 b))
      change 15 ≤ (sitesOn S A).length at u
      have na : (group S A).Nodup := pairsND.filter _
      have a := manyPairs S bad A
      have save := (saveGroup S bad A _ na (fun _ m => m) u (by omega)).1 a
      obtain ⟨ys,ny,h,l,t⟩ := peel S _ _ n na (groupActive S A u)
      have z := boundedMass S ys 210 (by
        intro p m
        have no : ¬211 ≤ cost S p := fun e => big ⟨p,((h p).mp m).1,e⟩
        omega)
      omega
    · have z := boundedMass S (active S) 192 (by
        intro p m
        have no : ¬193 ≤ cost S p := fun e => med ⟨p,m,e⟩
        omega)
      omega

#print axioms groupBudget
#print axioms active27
end
end Sites827.Rect
namespace Sites827.Rect
open Plane827 HullLoss827 Lean.Grind
noncomputable section
open Classical
set_option maxHeartbeats 1400000
variable {K : Type} [Field K] [IsCharP K 0]
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem cliqueLink (S : Config K) (A : Chart K) {q : Pair} (h : EndPair S A q)
    {i j : V} (a : innerSites S A q i) (b : innerSites S A q j) (d : i ≠ j) :
    link S q.1 q.2 i j := by
  have m (x : V) : x ∈ sitesOn S A ↔ A.On (S.pt x) := by simp [sitesOn,all]
  exact oppositeLink S A _ (fun x => (m x).mp) ((m _).mpr h.2.2.1) ((m _).mpr h.2.2.2)
    h.2.1 ((m _).mpr a.1) ((m _).mpr b.1) a.2 b.2 d

theorem closeStar (S : Config K) (root : ∀ z : K, 0 < z → ∃ w, w*w=z)
    {c e a i j : V} (lt : c<e) (ri : link S c e a i) (rj : link S c e a j) (ij : i ≠ j) :
    link S c e i j := by
  have ne := Fin.ne_of_lt lt
  have pr := linkProps S (c,e)
  have ⟨ma,mi⟩ := pr.2.2 _ _ ri
  have mj := (pr.2.2 _ _ rj).2
  have ai : a ≠ i := by rintro rfl; exact pr.2.1 _ ri
  have aj : a ≠ j := by rintro rfl; exact pr.2.1 _ rj
  obtain ⟨T,s,sim,tc,te,gen,u,v,eqT,nz⟩ := normalizeExplicit _ _ (S.sep c e ne)
  let p := fun i => T (S.pt i)
  have g (i j k : V) (a : i ≠ j) (b : i ≠ k) (d : j ≠ k) :=
    gen _ _ _ (S.general i j k a b d)
  have y (i : V) (m : i ∈ others c e) : (p i).2 ≠ 0 := by
    obtain ⟨h,k⟩ := otherMem.mp m
    have n := g c e i ne (Ne.symm k) (Ne.symm h)
    rw [tc,te] at n
    simp only [noncol] at n
    unfold p; grind
  obtain ⟨b,mb,xb⟩ := away p g [a,i,j] (by simp [ai,aj,ij]) (by simp)
  have pick : b=a ∨ link S c e a b := by
    simp at mb
    rcases mb with rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr ri
    · exact .inr rj
  have yb : (p b).2 ≠ 0 := by
    apply y
    rcases pick with rfl|r
    · exact ma
    · exact (pr.2.2 _ _ r).2
  let L := ((p b).1*(p b).1-(p b).2*(p b).2-1)/((p b).1*(p b).2)
  have hb : locus L (p b) := by unfold locus L; grind
  have ha : locus L (p a) := by
    rcases pick with rfl|r
    · exact hb
    · exact transfer (locusNZ yb hb) hb (linkEq S ne sim tc te r).symm
  have hy (k : V) (m : link S c e a k) : locus L (p k) :=
    transfer (locusNZ (y a ma) ha) ha (linkEq S ne sim tc te m)
  obtain ⟨U,r,su,hu,t,w,eqU,eqR⟩ := toRectExplicit L root
  obtain ⟨A,hA⟩ := composeChart u v t w (S.pt e) nz (eqR ▸ su.1)
  rw [← eqT,← eqU] at hA
  have xx (i : V) : A.X (S.pt i)=(U (p i)).1 := congrArg Prod.fst (hA (S.pt i))
  have yy (i : V) : A.Y (S.pt i)=(U (p i)).2 := congrArg Prod.snd (hA (S.pt i))
  have on (i : V) (h : locus L (p i)) : A.On (S.pt i) := by
    unfold Chart.On; rw [xx,yy]; exact hu _ h
  have hc := on c (by simp only [p,tc,locus]; grind)
  have he := on e (by simp only [p,te,locus]; grind)
  refine cliqueLink S A (q:=(c,e)) ⟨lt,?_,hc,he⟩ ⟨on i (hy i ri),mi⟩ ⟨on j (hy j rj),mj⟩ ij
  change A.Opp (S.pt c) (S.pt e)
  unfold Chart.Opp
  rw [xx,xx,yy,yy]; simp only [p,tc,te,eqU,Rotate]; grind

def touches (p : Pair) (c : V) := c=p.1 ∨ c=p.2
def meetAt (p q : Pair) := ∃ c, touches p c ∧ touches q c

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem exclusive (S : Config K) {p q : Pair} (l : p.1<p.2) (t : q.1<q.2)
    (m : meetAt p q) {i j : V} (a : link S p.1 p.2 i j) (b : link S q.1 q.2 i j) : p=q := by
  obtain ⟨c,u,v⟩ := m
  obtain ⟨r,h,k⟩ := a
  obtain ⟨s,x,y⟩ := b
  have eq : r=s := by
    have e : S.tri i j c r := by rcases u with rfl|rfl <;> assumption
    have f : S.tri i j c s := by rcases v with rfl|rfl <;> assumption
    exact ((S.spec _ _ _ _).mp e).2.symm.trans ((S.spec _ _ _ _).mp f).2
  subst s
  have d := S.sep _ _ ((S.spec _ _ _ _).mp h).1.1
  have aux (z : V) (w : S.tri i j z r) : z=p.1 ∨ z=p.2 := by
    rcases degreeTwo S.four d h k w with e|e|e
    · exact False.elim (Fin.ne_of_lt l (S.inj e))
    · exact .inl (S.inj e).symm
    · exact .inr (S.inj e).symm
  have := aux _ x
  have := aux _ y
  grind

theorem sizeEq (P Q : V → Prop) (h : ∀ i, P i ↔ Q i) : size P all=size Q all := by
  rw [funext (fun i => propext (h i))]

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [IsCharP K 0] in
theorem innerExact (S : Config K) (A : Chart K) {p : Pair} (h : EndPair S A p) :
    size (innerSites S A p) all + 2 = (sitesOn S A).length := by
  let P := innerSites S A p
  let Q := fun i => touches p i
  have u := splitSize P Q all
  have v := splitSize (fun i => i=p.1) (fun i => i=p.2) all
  have a := sizeOne (fun i => i=p.1) all (List.nodup_finRange _) (by grind)
  have b := sizeOne (fun i => i=p.2) all (List.nodup_finRange _) (by grind)
  have sub : (sitesOn S A).length ≤ size (fun i => P i ∨ Q i) all := by
    apply subSize (P:=fun i => A.On (S.pt i))
    intro i _ z
    simp only [P,Q,innerSites,touches,otherMem]
    grind
  change _ + _ = size Q all + _ at v
  have := innerSize S A h
  unfold P at u sub
  omega

theorem flipD (R : V → V → Prop) (sym : ∀ i j, R i j → R j i) (D : V → Prop) :
    tot all (fun i => (size (fun j => R i j ∧ D j) all:Int)) =
    tot all (fun i => if D i then (size (R i) all:Int) else 0) := by
  let F := fun i j => @ite Int (R i j ∧ D j) (Classical.propDecidable _) 1 0
  refine Eq.trans (b:=tot all (fun i => tot all (F i))) ?_ ?_
  · apply Fan.equalSum
    intro i _
    exact numTot all (fun j => R i j ∧ D j)
  rw [exchange]
  apply Fan.equalSum
  intro j _
  by_cases d : D j
  · rw [if_pos d]
    change _ = num all (R j)
    rw [numTot]
    apply Fan.equalSum
    intro i _
    unfold F
    grind
  · simp [F,d,fixedTot]

theorem roomThree (P Q U : V → Prop) (c : V) (x : ¬P c) (y : ¬Q c)
    (out : ∀ i, U i → ¬P i ∧ ¬Q i ∧ i≠c)
    (one : ∀ i j, P i ∧ Q i → P j ∧ Q j → i=j) :
    size P all + size Q all + size U all ≤ 37 := by
  have a := sizeOne _ all (List.nodup_finRange _) one
  have b := splitSize P Q all
  have d := sizeRoom (P:=U) (Q:=fun i => ¬(P i ∨ Q i)) c (by grind)
    (fun h => (out c h).2.2 rfl) (by grind)
  have e := sizes (fun i => P i ∨ Q i) all
  change _ + _ = 37 at e
  omega

theorem endpointBudget (S : Config K) (root : ∀ z : K, 0 < z → ∃ w, w*w=z)
    {p q : Pair} (lt : p.1<p.2) (mq : meetAt p q) (ne : p≠q)
    (B : Chart K) (hb : EndPair S B q) (P : V → Prop)
    (elig : ∀ i, P i → i ∈ others p.1 p.2)
    (cl : ∀ i j, P i → P j → i≠j → link S p.1 p.2 i j)
    (stay : ∀ i j, P i → link S p.1 p.2 i j → P j)
    (L : Nat) (cap : ∀ i, ¬P i → deg S p i ≤ L) :
    let n := size P all
    let r := 37 - (n + size (innerSites S B q) all)
    2*cost S p ≤ n*(n-1) + r*(min r L + 1) := by
  let R := link S p.1 p.2
  let Q := innerSites S B q
  let U := fun i => ¬P i ∧ ¬Q i ∧ i ∈ others p.1 p.2
  let D := fun i => ¬P i ∧ Q i
  let n := size P all
  let r := 37 - (n + size Q all)
  obtain ⟨sym,irr,mem⟩ := linkProps S p
  have ban (i j : V) (x : Q i) (y : Q j) (z : R i j) : False :=
    ne (exclusive S lt hb.1 mq z (cliqueLink S B hb x y (by rintro rfl; exact irr _ z)))
  have room : size U all ≤ r := by
    obtain ⟨c,x,y⟩ := mq
    have a (i : V) (m : i ∈ others p.1 p.2) : i≠c := by
      have := otherMem.mp m; unfold touches at x; grind
    have b : ¬Q c := by
      intro h; have := otherMem.mp h.2; unfold touches at y; grind
    have z := roomThree P Q U c (fun h => a c (elig c h) rfl) b
      (fun i u => ⟨u.1,u.2.1,a i u.2.2⟩) (by
        intro i j h k
        apply Classical.byContradiction; intro e
        exact ban i j h.2 k.2 (cl i j h.1 k.1 e))
    unfold r n; omega
  let d := fun i => size (fun j => R i j ∧ D j) all
  have small (i : V) : d i ≤ 1 := by
    apply sizeOne _ _ (List.nodup_finRange _)
    intro j k a b
    apply Classical.byContradiction; intro e
    exact ban j k a.2.2 b.2.2 (closeStar S root lt a.1 b.1 e)
  have zero (i : V) (h : ∀ j, R i j → ¬D j) : d i=0 := by
    have z (j : V) : ¬(R i j ∧ D j) := fun a => h j a.1 a.2
    simp [d,size,z]
  let f := fun i => (deg S p i:Int)
  let g := fun i => if P i then ((n-1:Nat):Int) else 0
  let w := fun i => @ite Int (U i) (Classical.propDecidable _) ((min r L + 1:Nat):Int) 0
  have bound : tot all (fun i => f i + (d i:Int)) ≤
      tot all (fun i => (@ite Int (D i) (Classical.propDecidable _) (f i) 0) + (g i + w i)) := by
    apply mono
    intro i _
    unfold f g w
    by_cases h : P i
    · have a : deg S p i + 1 ≤ n := sizeRoom i h (irr i) (stay i · h)
      have b := zero i (fun j l z => z.1 (stay i j h l))
      simp [h,D,U]; omega
    by_cases k : Q i
    · have b := zero i (fun j l z => ban i j k z.2 l)
      simp [h,D,U,k,b]
    by_cases e : i ∈ others p.1 p.2
    · have u : U i := ⟨h,k,e⟩
      have a := sizeRoom (P:=fun j => R i j ∧ ¬D j) i u (fun z => irr _ z.1)
        (fun j z => by
          have b : ¬P j := fun t => h (stay j i t (sym i j z.1))
          exact ⟨b,fun t => z.2 ⟨b,t⟩,(mem i j z.1).2⟩)
      have splitR : deg S p i ≤ size (fun j => R i j ∧ ¬D j) all + d i := by
        have sub := subSize (xs:=all) (P:=R i)
          (Q:=fun j => (R i j ∧ ¬D j) ∨ (R i j ∧ D j)) (by grind)
        have := splitSize (fun j => R i j ∧ ¬D j) (fun j => R i j ∧ D j) all
        change size (R i) all ≤ _ + size (fun j => R i j ∧ D j) all
        omega
      have := small i
      have := cap i h
      rw [if_pos u,if_neg h,if_neg (show ¬D i from fun z => k z.2)]
      omega
    · have z (j : V) : ¬R i j := fun l => e (mem i j l).1
      have b := zero i (fun j l => False.elim (z j l))
      have c : deg S p i=0 := by change size (R i) all=0; simp [size,z]
      simp [c,b,D,h,k,U,e]
  rw [addTotals,addTotals,addTotals] at bound
  have eq : tot all (fun i => (d i:Int))=tot all (fun i => @ite Int (D i) (Classical.propDecidable _) (f i) 0) :=
    flipD R sym D
  have a : tot all g = (n:Int)*((n-1:Nat):Int) := ifTot P _
  have b : tot all w = (size U all:Int)*((min r L+1:Nat):Int) := ifTot U _
  have t : 2*(cost S p:Int) ≤ tot all f := degreeSum S p
  have z := Nat.mul_le_mul_right (min r L+1) room
  change 2*cost S p ≤ n*(n-1) + r*(min r L + 1)
  rw [← Int.natCast_mul] at a b
  omega

theorem chartDegree (S : Config K) (root : ∀ z : K, 0 < z → ∃ w, w*w=z)
    {c e : V} (lt : c < e) (threshold : Nat) (low : 2 ≤ threshold)
    (a : V) (big : threshold < deg S (c,e) a) :
    ∃ A : Chart K, threshold+4 ≤ (sitesOn S A).length ∧ EndPair S A (c,e) := by
  have ne := Fin.ne_of_lt lt
  have irr := (linkProps S (c,e)).2.1
  let ys := all.filter (fun j => decide (link S c e a j))
  have deg : threshold+1 ≤ ys.length := big
  have ny : ys.Nodup := (List.nodup_finRange _).filter _
  have memY (j : V) (m : j ∈ ys) : j ∈ others c e ∧ link S c e a j := by
    have r : link S c e a j := of_decide_eq_true (List.mem_filter.mp m).2
    exact ⟨((linkProps S (c,e)).2.2 _ _ r).2,r⟩
  have ma : a ∈ others c e := by
    obtain ⟨j,m⟩ := List.exists_mem_of_length_pos (show 0<ys.length by omega)
    exact ((linkProps S (c,e)).2.2 _ _ (memY j m).2).1
  obtain ⟨T,s,sim,tc,te,gen,u,v,eqT,nz⟩ := normalizeExplicit _ _ (S.sep c e ne)
  let p := fun i => T (S.pt i)
  have g (i j k : V) (a : i ≠ j) (b : i ≠ k) (d : j ≠ k) :=
    gen _ _ _ (S.general i j k a b d)
  have y (i : V) (m : i ∈ others c e) : (p i).2 ≠ 0 := by
    obtain ⟨h,k⟩ := otherMem.mp m
    have n := g c e i ne (Ne.symm k) (Ne.symm h)
    rw [tc,te] at n
    simp only [noncol] at n
    unfold p; grind
  obtain ⟨b,mb,xb⟩ := away p g ys ny (by omega)
  let L := ((p b).1*(p b).1-(p b).2*(p b).2-1)/((p b).1*(p b).2)
  have hb : locus L (p b) := by have := y b (memY b mb).1; unfold locus L; grind
  have ha : locus L (p a) := transfer (locusNZ (y b (memY b mb).1) hb) hb
    (linkEq S ne sim tc te (memY b mb).2).symm
  have hy (j : V) (m : j ∈ ys) : locus L (p j) :=
    transfer (locusNZ (y a ma) ha) ha (linkEq S ne sim tc te (memY j m).2)
  obtain ⟨U,r,su,hu,t,w,eqU,eqR⟩ := toRectExplicit L root
  obtain ⟨A,hA⟩ := composeChart u v t w (S.pt e) nz (eqR ▸ su.1)
  rw [← eqT,← eqU] at hA
  have xx (i : V) : A.X (S.pt i)=(U (p i)).1 := congrArg Prod.fst (hA (S.pt i))
  have yy (i : V) : A.Y (S.pt i)=(U (p i)).2 := congrArg Prod.snd (hA (S.pt i))
  have on (i : V) (h : locus L (p i)) : A.On (S.pt i) := by
    unfold Chart.On; rw [xx,yy]; exact hu _ h
  have hc := on c (by simp only [p,tc,locus]; grind)
  have he := on e (by simp only [p,te,locus]; grind)
  refine ⟨A,?_,lt,?_,hc,he⟩
  · let Q := fun i => locus L (p i)
    let zs := (others c e).filter (fun i => decide (Q i))
    have sub : (a::ys) ⊆ zs := by
      intro i m
      apply List.mem_filter.mpr
      rcases List.mem_cons.mp m with rfl|u
      · exact ⟨ma,_root_.decide_eq_true ha⟩
      · exact ⟨(memY i u).1,_root_.decide_eq_true (hy i u)⟩
    have ndy : (a::ys).Nodup := List.nodup_cons.mpr ⟨fun m => irr a (memY a m).2,ny⟩
    have lz : threshold+2 ≤ zs.length := by
      have u := ndy.length_le_of_subset sub
      rw [List.length_cons] at u; omega
    have n : (c::e::zs).Nodup := by
      have nc (j : V) (m : j ∈ zs) := otherMem.mp (List.mem_filter.mp m).1
      have nzs : zs.Nodup := ((nd c).erase e).filter _
      simp only [List.nodup_cons,List.mem_cons]
      exact ⟨by grind,by grind,nzs⟩
    let P := fun i => A.On (S.pt i)
    have incl : (c::e::zs) ⊆ all.filter (fun i => decide (P i)) := by
      intro i mi
      apply List.mem_filter.mpr
      refine ⟨List.mem_finRange _,_root_.decide_eq_true ?_⟩
      simp only [List.mem_cons] at mi
      rcases mi with rfl|rfl|m
      · exact hc
      · exact he
      · exact on _ (of_decide_eq_true (List.mem_filter.mp m).2)
    exact Nat.le_trans (by simp; omega : threshold+4 ≤ (c::e::zs).length) (n.length_le_of_subset incl)
  · unfold Chart.Opp
    rw [xx,xx,yy,yy]; simp only [p,tc,te,eqU,Rotate]; grind

def Wide (S : Config K) (p : Pair) (n : Nat) :=
  ∃ A : Chart K, n+2 ≤ (sitesOn S A).length ∧ EndPair S A p

theorem widen (S : Config K) (root : ∀ z : K, 0 < z → ∃ w, w*w=z)
    {p q : Pair} (lt : p.1<p.2) (mq : meetAt p q) (ne : p≠q)
    {m : Nat} (b : Wide S q m) (t : Nat) (low : 2 ≤ t)
    (big : (37-m)*(t+1) < 2*cost S p) : Wide S p (t+2) := by
  obtain ⟨B,h,hb⟩ := b
  by_cases z : ∃ i, t < deg S p i
  · obtain ⟨i,u⟩ := z
    exact chartDegree S root lt t low i u
  have a := endpointBudget S root lt mq ne B hb (fun _ => False)
    (by simp) (by simp) (by simp) t (fun i _ => Nat.le_of_not_gt (fun e => z ⟨i,e⟩))
  have v := innerExact S B hb
  have zero : size (fun _ => False) all=0 := by simp [size]
  simp only [zero,Nat.zero_add,Nat.zero_mul] at a
  have u := Nat.mul_le_mul (show 37-size (innerSites S B q) all ≤ 37-m by omega)
    (Nat.add_le_add_right (Nat.min_le_right (37-size (innerSites S B q) all) t) 1)
  omega

theorem bothWide (S : Config K) (root : ∀ z : K, 0 < z → ∃ w, w*w=z)
    {p q : Pair} (lt : p.1<p.2) (lq : q.1<q.2) (mq : meetAt p q) (ne : p≠q)
    (a : 155 ≤ cost S p) (b : 155 ≤ cost S q) : Wide S p 13 := by
  have x : Wide S p 10 := chartAt S root lt 8 (by decide) (show 35*8 < 2*cost S p by omega)
  have rev : meetAt q p := by obtain ⟨c,u,v⟩ := mq; exact ⟨c,v,u⟩
  have y := widen S root lq rev (Ne.symm ne) x 10 (by decide) (by omega)
  exact widen S root lt mq ne y 11 (by decide) (by omega)

theorem smallPartner (S : Config K) (root : ∀ z : K, 0 < z → ∃ w, w*w=z)
    (bad : S.Counter) {p q : Pair} (mq : meetAt p q) (ne : p≠q)
    (A B : Chart K) (hp : EndPair S A p) (hq : EndPair S B q)
    (low : 15 ≤ (sitesOn S A).length) (le : (sitesOn S A).length ≤ (sitesOn S B).length) :
    cost S p ≤ 154 := by
  let P := innerSites S A p
  let n := size P all
  let m := size (innerSites S B q) all
  have x : n+2=(sitesOn S A).length := innerExact S A hp
  have y : m+2=(sitesOn S B).length := innerExact S B hq
  have cap := curveCap20 S bad B
  have z := endpointBudget S root hp.1 mq ne B hq P (fun _ h => h.2)
    (fun _ _ => cliqueLink S A hp) (fun i j h l => ⟨linksStay S A hp l h.1,
      ((linkProps S p).2.2 i j l).2⟩) 37 (fun i _ => by
        unfold deg size
        exact List.length_filter_le _ _)
  let r := 37-(n+m)
  change 2*cost S p ≤ n*(n-1)+r*(min r 37+1) at z
  have u := Nat.mul_le_mul (show r ≤ 37-2*n by unfold r; omega)
    (show min r 37+1 ≤ 37-2*n+1 by unfold r; omega)
  have check : ∀ i : Fin 19, 13 ≤ i.val →
      i.val*(i.val-1)+(37-2*i.val)*(37-2*i.val+1) ≤ 308 := by decide
  have := check ⟨n,by omega⟩ (by change 13≤n; omega)
  simp only at this
  omega

theorem heavyMatching (S : Config K) (root : ∀ z : K, 0 < z → ∃ w, w*w=z)
    (bad : S.Counter) {p q : Pair} (lt : p.1<p.2) (lq : q.1<q.2) (mq : meetAt p q)
    (a : 155 ≤ cost S p) (b : 155 ≤ cost S q) : p=q := by
  apply Classical.byContradiction
  intro ne
  have rev : meetAt q p := by obtain ⟨c,u,v⟩ := mq; exact ⟨c,v,u⟩
  obtain ⟨A,x,hp⟩ := bothWide S root lt lq mq ne a b
  obtain ⟨B,y,hq⟩ := bothWide S root lq lt rev (Ne.symm ne) b a
  by_cases le : (sitesOn S A).length ≤ (sitesOn S B).length
  · have := smallPartner S root bad mq ne A B hp hq x le
    omega
  · have := smallPartner S root bad rev (Ne.symm ne) B A hq hp y (by omega)
    omega

#print axioms heavyMatching

theorem heavy18 (S : Config K) (root : ∀ z : K, 0 < z → ∃ w, w*w=z)
    (bad : S.Counter) (xs : List Pair) (n : xs.Nodup)
    (h : ∀ p ∈ xs, p.1<p.2 ∧ 155 ≤ cost S p) : xs.length ≤ 18 := by
  suffices v : (ends xs).Nodup by
    have z := v.length_le_of_subset (show ends xs ⊆ all from fun _ _ => List.mem_finRange _)
    rw [endsLen] at z
    change 2*xs.length ≤ 37 at z
    omega
  induction xs with
  | nil => exact List.nodup_nil
  | cons p xs ih =>
    obtain ⟨a,b⟩ := p
    have u := h (a,b) List.mem_cons_self
    obtain ⟨m,d⟩ := List.nodup_cons.mp n
    have r (q : Pair) (v : q ∈ xs) := h q (List.mem_cons_of_mem _ v)
    have away (i : V) (v : i ∈ ends xs) : a ≠ i ∧ b ≠ i := by
      obtain ⟨⟨j,k⟩,mj,e⟩ := endsMem v
      have t := r (j,k) mj
      have dis : ¬meetAt (a,b) (j,k) := by
        intro z
        have eq := heavyMatching S root bad u.1 t.1 z u.2 t.2
        exact m (eq.symm ▸ mj)
      have no : ¬touches (a,b) i := fun z => dis ⟨i,z,e⟩
      simp [touches] at no
      grind
    simp only [ends,List.nodup_cons,List.mem_cons]
    exact ⟨fun f => f.elim (Fin.ne_of_lt u.1) (fun k => (away a k).1 rfl),
      fun k => (away b k).2 rfl,ih d r⟩

theorem duoLength (xs : List V) :
    2*(duos xs).length + xs.length = xs.length*xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [duos,List.length_append,List.length_map,List.length_cons,Nat.add_mul,Nat.mul_add,
      Nat.one_mul,Nat.mul_one]
    omega

def loadAt (S : Config K) (c : V) :=
  tot pairs (fun p => if touches p c then (cost S p:Int) else 0)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem loadCap (S : Config K) (c : V) : loadAt S c ≤ 630 := by
  let F := fun p q => touches p c ∧ incident S p q
  let f := fun p q => if F p q then (1:Int) else 0
  have eq : loadAt S c = tot pairs (fun p => tot pairs (f p)) := by
    apply Fan.equalSum
    intro p _
    by_cases h : touches p c
    · rw [if_pos h,costNum,numTot]
      apply Fan.equalSum
      intro q _
      simp [f,F,h]
    · simp [f,F,h,fixedTot]
  rw [eq,exchange]
  let ok := fun q : Pair => q.1≠c ∧ q.2≠c
  have sub : pairs.filter (testP ok) ⊆ duos (ns c) := by
    intro q m
    have ord : (ns c).Pairwise (· < ·) := (List.pairwise_lt_finRange _).sublist List.erase_sublist
    simp only [List.mem_filter,testP,decide_eq_true_eq,pairMem,ok] at m
    exact (duoMem _ ord _).mpr ⟨(mem _ _).mpr m.2.1,(mem _ _).mpr m.2.2,m.1⟩
  have top : num pairs ok ≤ 630 := by
    have h := List.Nodup.length_le_of_subset (pairsND.filter _) sub
    have l := duoLength (ns c)
    rw [len] at l
    change ((pairs.filter (testP ok)).length:Int) ≤ 630; omega
  apply Int.le_trans _ top
  rw [numTot]
  apply mono
  intro q _
  let ps := pairs.filter (testP (fun p => F p q))
  have count : tot pairs (fun p => f p q) = (ps.length:Int) := by
    change _ = num pairs (fun p => F p q)
    rw [numTot]
    apply Fan.equalSum
    intro p _
    unfold f; grind
  rw [count]
  have info (p : Pair) (m : p ∈ ps) : p.1<p.2 ∧ touches p c ∧ incident S p q := by
    simpa [ps,testP,pairMem,F] using m
  cases h : ps with
  | nil => simp; split <;> decide
  | cons p ys =>
    have u := info p (by rw [h]; simp)
    have a := (linkProps S p).2.2 _ _ u.2.2
    have b := otherMem.mp a.1
    have d := otherMem.mp a.2
    have v := u.2.1
    have good : ok q := by unfold touches at v; unfold ok; grind
    have n : ps.Nodup := pairsND.filter _
    rw [h,List.nodup_cons] at n
    have z : ys=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro r m
      have t := info r (by rw [h]; simp [m])
      have e := exclusive S u.1 t.1 ⟨c,u.2.1,t.2.1⟩ u.2.2 t.2.2
      exact n.1 (e.symm ▸ m)
    simp [good,z]

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem loadTotal (S : Config K) : tot all (loadAt S) = 2*S.collisionCount := by
  unfold loadAt
  rw [exchange,globalCount,← scale]
  apply Fan.equalSum
  intro p m
  have lt := (pairMem p).mp m
  have one (a : V) : size (fun i => i=a) all=1 := by
    have low := sizePos (P:=fun i => i=a) (xs:=all) ⟨a,List.mem_finRange _,rfl⟩
    have high := sizeOne (fun i => i=a) all (List.nodup_finRange _) (by grind)
    omega
  have e : size (touches p) all=2 := by
    have z := splitSize (fun i => i=p.1) (fun i => i=p.2) all
    have a (i : V) : ¬(i=p.1 ∧ i=p.2) := by grind
    have b : size (fun i => i=p.1 ∧ i=p.2) all=0 := by simp [size,a]
    rw [one,one,b,Nat.add_zero] at z
    exact z.symm
  rw [ifTot,e]
  rfl

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem loadTail (S : Config K) (bad : S.Counter) (t : Int) :
    10436 ≤ 37*t + (size (fun c => t < loadAt S c) all:Int)*(630-t) := by
  let P := fun c => t < loadAt S c
  have z : tot all (loadAt S) ≤ tot all (fun c => t + @ite Int (P c) (Classical.propDecidable _) (630-t) 0) := by
    apply mono
    intro c _
    have := loadCap S c
    unfold P
    split <;> omega
  rw [loadTotal,addTotals,fixedTot,ifTot] at z
  have a := S.necessaryPeak bad
  change _ ≤ 37*t + (size P all:Int)*(630-t) at z
  change _ ≤ 37*t + (size P all:Int)*(630-t)
  omega

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem endpointSpread (S : Config K) (bad : S.Counter) :
    17 ≤ size (fun c => 0 < loadAt S c) all ∧
    10 ≤ size (fun c => 154 < loadAt S c) all ∧
    1 ≤ size (fun c => 282 < loadAt S c) all := by
  have := loadTail S bad 0
  have := loadTail S bad 154
  have := loadTail S bad 282
  omega

#print axioms heavy18
#print axioms endpointSpread
end
end Sites827.Rect
namespace Sites827.Rect
open Plane827 HullLoss827 Lean.Grind
noncomputable section
open Classical
set_option maxHeartbeats 1400000
variable {K : Type} [Field K] [IsCharP K 0]
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

def interCount (S : Config K) (A B : Chart K) :=
  size (fun i => A.On (S.pt i) ∧ B.On (S.pt i)) all

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [IsCharP K 0] in
theorem interCountBound (S : Config K) (A B : Chart K) (diff : ¬A.Same B) :
    interCount S A B ≤ 4 := by
  apply Nat.le_of_not_gt
  intro h
  apply diff
  apply A.coincidence B S _ ((List.nodup_finRange _).filter _) h
  intro i m
  have z := (List.mem_filter.mp m).2
  simp at z
  exact z

theorem interCountTwo (S : Config K) (A B : Chart K) (diff : ¬A.Same B)
    (l : 5 ≤ (sitesOn S A).length) {p : Pair} (a : p ∈ group S A) (b : p ∈ group S B) :
    interCount S A B ≤ 2 := by
  have ha := (inGroup S A p).mp a
  have hb := (inGroup S B p).mp b
  have e (i : V) (x : A.On (S.pt i) ∧ B.On (S.pt i)) : i=p.1 ∨ i=p.2 := by
    apply Classical.byContradiction
    intro no
    have m : innerSites S A p i := ⟨x.1,otherMem.mpr (by grind)⟩
    apply diff
    apply A.coincidence B S (sitesOn S A) ((List.nodup_finRange _).filter _) l
    intro j h
    have v : A.On (S.pt j) := of_decide_eq_true (List.mem_filter.mp h).2
    refine ⟨v,?_⟩
    by_cases t : j=p.1 ∨ j=p.2 ∨ i=j
    · rcases t with rfl|rfl|rfl
      · exact hb.2.2.1
      · exact hb.2.2.2
      · exact x.2
    exact linksStay S B hb (cliqueLink S A ha m ⟨v,otherMem.mpr (by grind)⟩ (by grind)) x.2
  have u := subSize (xs:=all) (fun i _ => e i)
  have := sizeOne (fun i => i=p.1) all (List.nodup_finRange _) (by grind)
  have := sizeOne (fun i => i=p.2) all (List.nodup_finRange _) (by grind)
  have := splitSize (fun i => i=p.1) (fun i => i=p.2) all
  unfold interCount; omega

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [IsCharP K 0] in
theorem twoRoom (S : Config K) (A B : Chart K) :
    (sitesOn S A).length + (sitesOn S B).length ≤ 37 + interCount S A B := by
  have u := splitSize (fun i => A.On (S.pt i)) (fun i => B.On (S.pt i)) all
  have z := sizes (fun i => A.On (S.pt i) ∨ B.On (S.pt i)) all
  change _ + _ = 37 at z
  change size (fun i => A.On (S.pt i)) all + size (fun i => B.On (S.pt i)) all ≤ _
  unfold interCount; omega

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [IsCharP K 0] in
theorem threeRoom (S : Config K) (A B C : Chart K) :
    (sitesOn S A).length + (sitesOn S B).length + (sitesOn S C).length ≤
    37 + interCount S A B + interCount S A C + interCount S B C :=
  tripleSize (fun i => A.On (S.pt i)) (fun i => B.On (S.pt i)) (fun i => C.On (S.pt i)) all

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem group14 (S : Config K) (A : Chart K) (l : 14 ≤ (sitesOn S A).length) :
    group S A ⊆ active S := by
  intro p m
  have hp := (inGroup S A p).mp m
  have onSite (i : V) (a : A.On (S.pt i)) : i ∈ sitesOn S A :=
    List.mem_filter.mpr ⟨List.mem_finRange _,_root_.decide_eq_true a⟩
  have z := oppositeSides S A (sitesOn S A) ((List.nodup_finRange _).filter _)
    (fun _ u => of_decide_eq_true (List.mem_filter.mp u).2)
    (onSite _ hp.2.2.1) (onSite _ hp.2.2.2) hp.2.1
  have := Nat.le_trans (Nat.mul_le_mul (show 12 ≤ (sitesOn S A).length-2 by omega)
    (show 11 ≤ (sitesOn S A).length-3 by omega)) z
  exact List.mem_filter.mpr ⟨(pairMem p).mpr hp.1,_root_.decide_eq_true (by unfold cost; omega)⟩


def loss (S : Config K) (A B : Chart K) := if interCount S A B ≤ 2 then 1 else (0:Nat)

theorem lossBound (S : Config K) (A B : Chart K) (diff : ¬A.Same B)
    (l : 14 ≤ (sitesOn S A).length)
    (xs : List Pair) (nd : xs.Nodup) (a : xs ⊆ group S A) (b : xs ⊆ group S B) :
    xs.length ≤ loss S A B := by
  cases xs with
  | nil => simp
  | cons p xs =>
    have u := interCountTwo S A B diff (by omega) (a List.mem_cons_self) (b List.mem_cons_self)
    have v := endsUnique S A _ nd (fun p m => (inGroup S A p).mp (a m))
    let P := fun i => A.On (S.pt i) ∧ B.On (S.pt i)
    have sub : ends (p::xs) ⊆ all.filter (testP P) := by
      intro i h
      obtain ⟨q,m,e⟩ := endsMem h
      have x := (inGroup S A q).mp (a m)
      have y := (inGroup S B q).mp (b m)
      apply List.mem_filter.mpr
      refine ⟨List.mem_finRange _,?_⟩
      simp only [testP,decide_eq_true_eq]
      rcases e with rfl|rfl
      · exact ⟨x.2.2.1,y.2.2.1⟩
      · exact ⟨x.2.2.2,y.2.2.2⟩
    have z := v.length_le_of_subset sub
    rw [endsLen] at z
    change 2*(p::xs).length ≤ interCount S A B at z
    rw [loss,if_pos u]; omega

theorem trim (S : Config K) (A B : Chart K) (diff : ¬A.Same B)
    (l : 14 ≤ (sitesOn S A).length)
    (xs : List Pair) (nd : xs.Nodup) (b : xs ⊆ group S B) :
    ∃ ys : List Pair, ys.Nodup ∧ (∀ p, p ∈ ys ↔ p ∈ xs ∧ p ∉ group S A) ∧
      xs.length ≤ ys.length + loss S A B := by
  let zs := xs.filter (fun p => decide (p ∈ group S A))
  have sub : zs ⊆ xs := fun _ h => (List.mem_filter.mp h).1
  have n : zs.Nodup := nd.filter _
  have u := lossBound S A B diff l zs n
    (fun _ m => of_decide_eq_true (List.mem_filter.mp m).2) (fun _ m => b (sub m))
  obtain ⟨ys,ny,h,e,_⟩ := peel S xs zs nd n sub
  refine ⟨ys,ny,?_,by omega⟩
  intro p
  rw [h]; simp [zs]; grind

theorem matchMass (S : Config K) (root : ∀ z : K, 0 < z → ∃ w, w*w=z)
    (bad : S.Counter) (xs : List Pair) (n : xs.Nodup) (s : xs ⊆ pairs)
    (c : Nat) (lo : 154 ≤ c) (top : ∀ p ∈ xs, cost S p ≤ c) :
    mass S xs ≤ 154*xs.length+18*((c:Int)-154) := by
  let ys := xs.filter (fun p => decide (155 ≤ cost S p))
  have ny : ys.Nodup := n.filter _
  have sub : ys ⊆ xs := fun _ h => (List.mem_filter.mp h).1
  have l := heavy18 S root bad ys ny (fun p m =>
    ⟨(pairMem p).mp (s (sub m)),of_decide_eq_true (List.mem_filter.mp m).2⟩)
  obtain ⟨zs,_,h,u,v⟩ := peel S xs ys n ny sub
  have a := boundedMass S ys c (fun p m => top p (sub m))
  have b := boundedMass S zs 154 (by
    intro p m
    obtain ⟨i,j⟩ := (h p).mp m
    have z : ¬155 ≤ cost S p := fun e => j (List.mem_filter.mpr ⟨i,_root_.decide_eq_true e⟩)
    omega)
  have := Int.mul_le_mul_of_nonneg_left (show (ys.length:Int) ≤ 18 by omega)
    (show 0 ≤ (c:Int)-154 by omega)
  rw [Int.sub_mul,Int.mul_comm _ 18] at this
  omega

def Saves (k d n : Nat) (w : Int) : Prop :=
  (d ≤ 1 → w ≤ 175*n+7) ∧
  (w + 177 ≤ 192*n+95*d) ∧
  (k ≤ 19 → 15 ≤ k → w + 279 ≤ 192*n+95*d) ∧
  (15 ≤ k → w + 357 ≤ 210*n+107*d) ∧
  (16 ≤ k → d=0 → w + 527 ≤ 227*n) ∧
  (15 ≤ k → k ≤ 17 → d=0 → w + 90 ≤ 154*n) ∧
  (k=15 → w + 385 ≤ 210*n+121*d)

theorem savings (S : Config K) (bad : S.Counter) (A : Chart K) (xs : List Pair)
    (n : xs.Nodup) (s : xs ⊆ group S A) (d : Nat) (small : d ≤ 2)
    (l : 14 ≤ (sitesOn S A).length) (m : (sitesOn S A).length ≤ 10+xs.length+d) :
    Saves (sitesOn S A).length d xs.length (mass S xs) := by
  have cap := curveCap20 S bad A
  have t := groupBudget S A xs (by omega) n (fun p h => (inGroup S A p).mp (s h)) (by omega)
  dsimp only at t; unfold Saves mass
  generalize he : (sitesOn S A).length = k at *
  have v : k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 := by omega
  rcases v with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

def Ceiling (S : Config K) (xs : List Pair) (n : Nat) := ∀ p ∈ xs, cost S p ≤ n

theorem chooseGroup (S : Config K) (root : ∀ z : K, 0 < z → ∃ w, w*w=z)
    (xs : List Pair) (sub : xs ⊆ pairs) (low : ¬ Ceiling S xs 175) :
    ∃ A : Chart K, (∃ p ∈ xs, p ∈ group S A) ∧ 14 ≤ (sitesOn S A).length ∧
      ((sitesOn S A).length ≤ 15 → Ceiling S xs 210) ∧
      ((sitesOn S A).length ≤ 14 → Ceiling S xs 192) := by
  have pick (t c : Nat) (l : 2 ≤ t) (u : 35*t < 2*(c+1)) (h : ¬Ceiling S xs c) :
      ∃ A : Chart K, (∃ p ∈ xs, p ∈ group S A) ∧ t+4 ≤ (sitesOn S A).length := by
    apply Classical.byContradiction
    intro no
    apply h
    intro p m
    apply Nat.le_of_not_gt
    intro b
    obtain ⟨A,a,hp⟩ := chartAt S root ((pairMem p).mp (sub m)) t l
      (Nat.lt_of_lt_of_le u (Nat.mul_le_mul_left 2 b))
    exact no ⟨A,⟨p,m,(inGroup S A _).mpr hp⟩,a⟩
  by_cases a : Ceiling S xs 210
  · by_cases b : Ceiling S xs 192
    · obtain ⟨A,h,l⟩ := pick 10 175 (by decide) (by decide) low
      exact ⟨A,h,l,fun _ => a,fun _ => b⟩
    obtain ⟨A,h,l⟩ := pick 11 192 (by decide) (by decide) b
    exact ⟨A,h,by omega,fun _ => a,by intro; omega⟩
  obtain ⟨A,h,l⟩ := pick 12 210 (by decide) (by decide) a
  exact ⟨A,h,by omega,by intro; omega,by intro; omega⟩

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [IsCharP K 0] in
theorem differentGroup (S : Config K) (A B : Chart K) (p : Pair)
    (no : p ∉ group S A) (yes : p ∈ group S B) : ¬A.Same B := by
  intro eq
  have h := (inGroup S B p).mp yes
  exact no ((inGroup S A p).mpr ⟨h.1,(eq.2 _ _).mpr h.2.1,
      (eq.1 _).mpr h.2.2.1,(eq.1 _).mpr h.2.2.2⟩)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [IsCharP K 0] in
theorem lossNum (S : Config K) (A B : Chart K) (diff : ¬A.Same B) :
    loss S A B ≤ 1 ∧ interCount S A B + 2*loss S A B ≤ 4 := by
  have := interCountBound S A B diff
  unfold loss; split <;> omega

theorem jointArithmetic (a b c d e i j k r : Nat) (x y z w : Int)
    (la : 15 ≤ a) (lb : 14 ≤ b) (lc : 14 ≤ c) (early : b=14 → 18 ≤ a)
    (room : a+b+c+2*(d+e) ≤ 49)
    (sa : Saves a 0 i x) (sb : Saves b d j y) (sc : Saves c e k z)
    (high : w ≤ 227*r+124) (mid : a ≤ 15 ∨ b ≤ 15 ∨ c ≤ 15 → w ≤ 210*r)
    (low : b ≤ 14 ∨ c ≤ 14 → w ≤ 192*r)
    (massive : 5218 ≤ x+y+z+w) : 30 ≤ i+j+k+r := by
  by_cases u : b ≤ 14 ∨ c ≤ 14
  · have := low u
    have := sa.2.1
    have := sb.2.1
    have := sc.2.1
    by_cases h : d+e ≤ 1
    · omega
    have := sa.2.2.1 (by omega) la
    omega
  by_cases v : a ≤ 15 ∨ b ≤ 15 ∨ c ≤ 15
  · have := mid v
    by_cases h : d+e ≤ 1
    · have := sa.2.2.2.1 la
      have := sb.2.2.2.1 (by omega)
      have := sc.2.2.2.1 (by omega)
      omega
    have := sa.2.2.2.2.2.2 (by omega)
    have := sb.2.2.2.2.2.2 (by omega)
    have := sc.2.2.2.2.2.2 (by omega)
    omega
  have := sa.2.2.2.2.1 (by omega) rfl
  have := sb.2.2.2.2.1 (by omega) (by omega)
  have := sc.2.2.2.2.1 (by omega) (by omega)
  omega

theorem jointBound (S : Config K) (root : ∀ z : K, 0 < z → ∃ w, w*w=z)
    (bad : S.Counter) (peak : 5218 ≤ mass S (active S)) : 30 ≤ (active S).length := by
  have n : (active S).Nodup := pairsND.filter _
  have sub : active S ⊆ pairs := fun _ m => (List.mem_filter.mp m).1
  by_cases first : Ceiling S (active S) 192
  · have := matchMass S root bad _ n sub 192 (by decide) first
    omega
  have short : (active S).length < 30 ∨ 30 ≤ (active S).length := by omega
  rcases short with short|done
  case inr => exact done
  obtain ⟨A,_,la,topA,up⟩ := chooseGroup S root _ sub (fun h => first (fun p m => Nat.le_trans (h p m) (by decide)))
  have a : 15 ≤ (sitesOn S A).length := Nat.le_of_not_gt (fun e => first (up (by omega)))
  have na : (group S A).Nodup := pairsND.filter _
  have sa := savings S bad A _ na (fun _ m => m) 0 (by decide) la (manyPairs S bad A)
  obtain ⟨ys,ny,h,l,t⟩ := peel S _ _ n na (group14 S A la)
  have sy : ys ⊆ pairs := fun p m => sub ((h p).mp m).1
  by_cases second : Ceiling S ys 175
  · have := boundedMass S ys 175 second
    have := sa.1 (by decide)
    omega
  obtain ⟨B,⟨q,mq,bq⟩,lb,ub,vb⟩ := chooseGroup S root ys sy second
  have early : (sitesOn S B).length = 14 → 18 ≤ (sitesOn S A).length := by
    intro eq
    by_cases small : (sitesOn S A).length ≤ 17
    · have := matchMass S root bad ys ny sy 192 (by decide) (vb (by omega))
      have := sa.2.2.2.2.2.1 a small rfl
      omega
    omega
  have ab := differentGroup S A B q ((h q).mp mq).2 bq
  have ⟨d,abRoom⟩ := lossNum S A B ab
  obtain ⟨bs,nb,bm,bl⟩ := trim S A B ab la (group S B) (pairsND.filter _) (fun _ m => m)
  have mb := manyPairs S bad B
  have sb := savings S bad B bs nb (fun p m => ((bm p).mp m).1) _ (Nat.le_trans d (by decide)) lb (by omega)
  have bsSub : bs ⊆ ys := by
    intro p m
    obtain ⟨i,j⟩ := (bm p).mp m
    exact (h p).mpr ⟨group14 S B lb i,j⟩
  obtain ⟨zs,nz,g,o,f⟩ := peel S _ _ ny nb bsSub
  have zy : zs ⊆ ys := fun p m => ((g p).mp m).1
  have sz : zs ⊆ pairs := fun _ m => sy (zy m)
  by_cases third : Ceiling S zs 175
  · have := boundedMass S zs 175 third
    have := sa.1 (by decide)
    have := sb.1 d
    omega
  by_cases stop : 15 ≤ (sitesOn S B).length ∧ Ceiling S zs 192
  · have := boundedMass S zs 192 stop.2
    have := twoRoom S A B
    have ca := curveCap20 S bad A
    have cb := curveCap20 S bad B
    have xa := sa.2.1
    have xb := sb.2.1
    have ya := sa.2.2.1
    have yb := sb.2.2.1
    omega
  obtain ⟨C,⟨p,mp,cp⟩,lc,uc,vc⟩ := chooseGroup S root zs sz third
  have ac := differentGroup S A C p ((h p).mp (zy mp)).2 cp
  have bc := differentGroup S B C p (fun m => ((g p).mp mp).2
    ((bm p).mpr ⟨m,((h p).mp (zy mp)).2⟩)) cp
  have acRoom := (lossNum S A C ac).2
  have bcRoom := (lossNum S B C bc).2
  have tr := threeRoom S A B C
  have room : (sitesOn S A).length+(sitesOn S B).length+(sitesOn S C).length+
      2*(loss S A B+(loss S A C+loss S B C)) ≤ 49 := by omega
  have one : loss S A C+loss S B C ≤ 2 := by omega
  obtain ⟨us,nu,um,ul⟩ := trim S A C ac la (group S C) (pairsND.filter _) (fun _ m => m)
  obtain ⟨cs,nc,cm,cl⟩ := trim S B C bc lb us nu (fun i m => ((um i).mp m).1)
  have mc := manyPairs S bad C
  have sc := savings S bad C cs nc (fun i m => ((um i).mp ((cm i).mp m).1).1) _
    one lc (by omega)
  have csSub : cs ⊆ zs := by
    intro i m
    obtain ⟨x,y⟩ := (cm i).mp m
    obtain ⟨u,v⟩ := (um i).mp x
    exact (g i).mpr ⟨(h i).mpr ⟨group14 S C lc u,v⟩,fun j => y ((bm i).mp j).1⟩
  obtain ⟨rs,nr,r,lr,fr⟩ := peel S _ _ nz nc csSub
  have rz : rs ⊆ zs := fun i m => ((r i).mp m).1
  have subActive (i : Pair) (m : i ∈ rs) := ((h i).mp (zy (rz m))).1
  have high := restBound S root bad rs nr (fun _ m => sz (rz m))
  have result := jointArithmetic _ _ _ _ _ _ _ _ _ _ _ _ _ a lb lc early room sa sb sc high
    (by
      rintro (u|u|u)
      · exact boundedMass S rs 210 (fun i m => topA u i (subActive i m))
      · exact boundedMass S rs 210 (fun i m => ub u i (zy (rz m)))
      · exact boundedMass S rs 210 (fun i m => uc u i (rz m)))
    (by
      rintro (u|u)
      · exact boundedMass S rs 192 (fun i m => vb u i (zy (rz m)))
      · exact boundedMass S rs 192 (fun i m => vc u i (rz m)))
    (by omega)
  omega

theorem active30 (S : Config K) (root : ∀ z : K, 0 < z → ∃ w, w*w=z)
    (bad : S.Counter) : 30 ≤ (active S).length := by
  apply jointBound S root bad
  rw [← activeMass]
  exact S.necessaryPeak bad

theorem light12 (S : Config K) (root : ∀ z : K, 0 < z → ∃ w, w*w=z)
    (bad : S.Counter) :
    12 ≤ ((active S).filter (fun p => decide (cost S p < 155))).length := by
  let f := fun p => decide (155 ≤ cost S p)
  have n : (active S).Nodup := pairsND.filter _
  have top := heavy18 S root bad ((active S).filter f) (n.filter _) (by
    intro p m
    obtain ⟨a,b⟩ := List.mem_filter.mp m
    exact ⟨(pairMem p).mp (List.mem_filter.mp a).1,of_decide_eq_true b⟩)
  have z := filteredLen (active S) f
  have eq : (fun p => !f p) = (fun p => decide (cost S p < 155)) := by
    funext p; by_cases h : 155 ≤ cost S p
    · simp [f,h,show ¬cost S p < 155 by omega]
    · simp [f,h,show cost S p < 155 by omega]
  rw [eq] at z
  have := active30 S root bad
  omega

#print axioms active30
#print axioms light12
end
end Sites827.Rect
namespace Sites827.Rect
open Plane827 HullLoss827 Lean.Grind
noncomputable section
open Classical
set_option maxHeartbeats 1400000
variable {K : Type} [Field K] [IsCharP K 0]
namespace IndependentStudy

def draws : Nat → List V → List (List V)
  | 0,_ => [[]]
  | k+1,xs => xs.flatMap (fun a => (draws k (xs.erase a)).map (a :: ·))

def fall : Nat → Nat → Nat
  | 0,_ => 1
  | k+1,n => n*fall k (n-1)

theorem flatLen {α β : Type} (xs : List α) (f : α → List β) (m : Nat)
    (h : ∀ a ∈ xs, (f a).length=m) : (xs.flatMap f).length=xs.length*m := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons,List.length_append,h a List.mem_cons_self,
      ih (fun i v => h i (List.mem_cons_of_mem _ v)),List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem drawLen (k : Nat) (xs : List V) : (draws k xs).length=fall k xs.length := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    rw [draws,fall]
    apply flatLen
    intro a m
    rw [List.length_map,ih,List.length_erase_of_mem m]

theorem flatND {α β : Type} (xs : List α) (f : α → List β) (n : xs.Nodup)
    (h : ∀ a ∈ xs, (f a).Nodup) (u : ∀ a b t, t ∈ f a → t ∈ f b → a=b) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    obtain ⟨z,d⟩ := List.nodup_cons.mp n
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨h _ List.mem_cons_self,ih d (fun i m => h i (List.mem_cons_of_mem _ m)),?_⟩
    rintro t mt _ mv rfl
    obtain ⟨b,mb,v⟩ := List.mem_flatMap.mp mv
    exact z ((u _ _ _ mt v).symm ▸ mb)

theorem drawND (k : Nat) (xs : List V) (n : xs.Nodup) : (draws k xs).Nodup := by
  induction k generalizing xs with
  | zero => simp [draws]
  | succ k ih =>
    rw [draws]
    apply flatND _ _ n
    · intro a _
      rw [List.Nodup,List.pairwise_map]
      exact (ih _ (n.erase a)).imp (by simp)
    · intro a b t x y
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp x
      obtain ⟨j,_,e⟩ := List.mem_map.mp y
      exact (List.cons.inj e).1.symm

theorem drawMem (k : Nat) (xs ys : List V) (n : xs.Nodup) :
    ys ∈ draws k xs ↔ ys.length=k ∧ ys.Nodup ∧ ys ⊆ xs := by
  induction k generalizing xs ys with
  | zero => cases ys <;> simp [draws]
  | succ k ih =>
    cases ys with
    | nil => simp [draws]
    | cons a ys =>
      simp only [draws,List.mem_flatMap,List.mem_map,List.cons.injEq,List.length_cons,
        Nat.succ.injEq,List.nodup_cons]
      constructor
      · rintro ⟨b,m,t,w,rfl,rfl⟩
        obtain ⟨l,d,s⟩ := (ih _ _ (n.erase _)).mp w
        refine ⟨l,⟨fun z => (n.mem_erase_iff.mp (s z)).1 rfl,d⟩,?_⟩
        intro i v
        rcases List.mem_cons.mp v with rfl|u
        · exact m
        · exact (n.mem_erase_iff.mp (s u)).2
      · rintro ⟨l,⟨z,d⟩,s⟩
        refine ⟨a,s List.mem_cons_self,ys,(ih _ _ (n.erase a)).mpr ⟨l,d,?_⟩,rfl,rfl⟩
        intro i m
        exact n.mem_erase_iff.mpr ⟨fun e => z (e ▸ m),s (List.mem_cons_of_mem _ m)⟩

def Independent (S : Config K) (xs : List V) :=
  ∀ c ∈ xs, ∀ e ∈ xs, c<e → (c,e) ∉ active S

theorem uniqueThird (S : Config K) {xs : List V} (ind : Independent S xs)
    {a b c e : V} {r : K} (mc : c ∈ xs) (me : e ∈ xs)
    (u : S.tri a b c r) (v : S.tri a b e r) : c=e := by
  have act (i j : V) (l : i<j) (x : S.tri a b i r) (y : S.tri a b j r) : (i,j) ∈ active S := by
    have find : ∃ p ∈ pairs, incident S (i,j) p := by
      have ne := ((S.spec _ _ _ _).mp x).1.1
      by_cases w : a<b
      · exact ⟨(a,b),(pairMem _).mpr w,r,x,y⟩
      exact ⟨(b,a),(pairMem _).mpr (show b<a by grind),r,swapEdge (S.rotate x),swapEdge (S.rotate y)⟩
    obtain ⟨p,m,h⟩ := find
    have pos : 0 < num pairs (incident S (i,j)) := by
      have u : p ∈ pairs.filter (testP (incident S (i,j))) := by simp [testP,m,h]
      have z := List.length_pos_of_mem u
      change 0 < ((pairs.filter (testP (incident S (i,j)))).length:Int)
      omega
    rw [← costNum] at pos
    exact List.mem_filter.mpr ⟨(pairMem _).mpr l,_root_.decide_eq_true (by omega)⟩
  have x : ¬ c<e := fun l => ind c mc e me l (act c e l u v)
  have y : ¬ e<c := fun l => ind e me c mc l (act e c l v u)
  grind

theorem onlyVertex (S : Config K) (bad : S.Counter) {xs : List V} (ind : Independent S xs)
    {ys : List V} (sub : ys ⊆ xs) (n : ys.Nodup) (l : ys.length=5) :
    ∃ a b c d e r, S.free ys a b c d e r := by
  have no : ¬S.bad ys := by
    rintro ⟨a,b,c,e,r,m,h,ne,u,v⟩
    exact ne (uniqueThird S ind (sub m.2.2) (sub h) u v)
  obtain ⟨a,b,c,d,e,r,h,_⟩ := S.coverage l (bad ys n l) no
  exact ⟨a,b,c,d,e,r,h⟩

def Inc (S : Config K) (ys zs : List V) :=
  ∃ a b c d e r, zs=[a,b,c,d] ∧ (∀ i, i ∈ ys ↔ i ∈ [a,b,c,d,e]) ∧
    S.tri a b c r ∧ S.tri a d e r

def eight (a b c d e : V) : List (List V) :=
  [[a,b,c,d],[a,b,c,e],[a,c,b,d],[a,c,b,e],[a,d,e,b],[a,d,e,c],[a,e,d,b],[a,e,d,c]]

theorem eightND {a b c d e : V} (n : [a,b,c,d,e].Nodup) : (eight a b c d e).Nodup := by
  simp at n
  simp [eight]; grind

omit [IsCharP K 0] in
theorem eightInc (S : Config K) {xs ys : List V} (n : xs.Nodup) (sub : ys ⊆ xs)
    {a b c d e : V} {r : K} (h : S.free ys a b c d e r) :
    eight a b c d e ⊆ (draws 4 xs).filter (testP (Inc S ys)) := by
  obtain ⟨nd,eq,x,y,_⟩ := h
  have s (i : V) (m : i ∈ [a,b,c,d,e]) := sub ((eq i).mpr m)
  have aux (i j k l : V) (p : S.tri a i j r) (q : S.tri a k l r)
      (z : ∀ t, t ∈ [a,b,c,d,e] ↔ t ∈ [a,i,j,k,l]) (u : [a,i,j,k].Nodup) :
      [a,i,j,k] ∈ (draws 4 xs).filter (testP (Inc S ys)) := by
    simp only [List.mem_filter,testP,decide_eq_true_eq,drawMem _ _ _ n]
    refine ⟨⟨rfl,u,?_⟩,a,i,j,k,l,r,rfl,fun t => (eq t).trans (z t),p,q⟩
    intro t m
    apply s
    apply (z t).mpr
    simp at m ⊢; grind
  simp at nd
  intro t m
  simp [eight] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact aux b c d e x y (by simp) (by simp; grind)
  · exact aux b c e d x (swapEdge y) (by simp; grind) (by simp; grind)
  · exact aux c b d e (swapEdge x) y (by simp; grind) (by simp; grind)
  · exact aux c b e d (swapEdge x) (swapEdge y) (by simp; grind) (by simp; grind)
  · exact aux d e b c y x (by simp; grind) (by simp; grind)
  · exact aux d e c b y (swapEdge x) (by simp; grind) (by simp; grind)
  · exact aux e d b c (swapEdge y) x (by simp; grind) (by simp; grind)
  · exact aux e d c b (swapEdge y) (swapEdge x) (by simp; grind) (by simp; grind)

theorem sameSupport (S : Config K) {xs ys us zs : List V} (ind : Independent S xs)
    (a : ys ⊆ xs) (b : us ⊆ xs) (x : Inc S ys zs) (y : Inc S us zs) : us ⊆ ys := by
  obtain ⟨i,j,k,l,m,r,rfl,h,t,u⟩ := x
  obtain ⟨v,w,p,q,o,s,e,g,z,f⟩ := y
  simp at e
  obtain ⟨rfl,rfl,rfl,rfl⟩ := e
  have eq := ((S.spec _ _ _ _).mp t).2.symm.trans ((S.spec _ _ _ _).mp z).2
  subst s
  have w := uniqueThird S ind (a ((h m).mpr (by simp))) (b ((g o).mpr (by simp))) u f
  subst o
  exact fun i x => (h i).mpr ((g i).mp x)

def hits (S : Config K) (xs zs : List V) := num (draws 5 xs) (fun ys => Inc S ys zs)

theorem hitCap (S : Config K) (xs zs : List V) (n : xs.Nodup) (ind : Independent S xs) :
    hits S xs zs ≤ 120 := by
  let ts := (draws 5 xs).filter (testP (fun ys => Inc S ys zs))
  change (ts.length:Int) ≤ 120
  have info (ys : List V) (m : ys ∈ ts) :
      (ys.length=5 ∧ ys.Nodup ∧ ys ⊆ xs) ∧ Inc S ys zs := by
    simpa only [ts,List.mem_filter,testP,decide_eq_true_eq,drawMem _ _ _ n] using m
  by_cases e : ts=[]
  · simp [e]
  obtain ⟨ys,m⟩ := List.exists_mem_of_ne_nil _ e
  obtain ⟨⟨l,d,a⟩,x⟩ := info ys m
  have sub : ts ⊆ draws 5 ys := by
    intro us v
    obtain ⟨⟨k,g,b⟩,y⟩ := info us v
    exact (drawMem _ _ _ d).mpr ⟨k,g,sameSupport S ind a b x y⟩
  have nd : ts.Nodup := (drawND _ xs n).filter _
  have := nd.length_le_of_subset sub
  rw [drawLen,l] at this
  change ts.length ≤ 120 at this
  omega

theorem countLower (S : Config K) (bad : S.Counter) (xs : List V)
    (n : xs.Nodup) (ind : Independent S xs) :
    (fall 5 xs.length:Int)*8 ≤ tot (draws 4 xs) (hits S xs) := by
  rw [← drawLen,← fixedTot]
  let f := fun ys zs => if Inc S ys zs then (1:Int) else 0
  have h : tot (draws 4 xs) (hits S xs) =
      tot (draws 5 xs) (fun ys => tot (draws 4 xs) (f ys)) := by
    rw [exchange]
    apply Fan.equalSum
    intro zs _
    exact numTot _ _
  rw [h]
  apply mono
  intro ys m
  obtain ⟨l,nd,sub⟩ := (drawMem _ _ _ n).mp m
  obtain ⟨a,b,c,d,e,r,u⟩ := onlyVertex S bad ind sub nd l
  have bound := (eightND u.1).length_le_of_subset (eightInc S n sub u)
  change 8 ≤ (num (draws 4 xs) (Inc S ys)).toNat at bound
  change 8 ≤ tot (draws 4 xs) (fun zs => if Inc S ys zs then (1:Int) else 0)
  rw [← numTot]
  omega

theorem countUpper (S : Config K) (xs : List V) (n : xs.Nodup) (ind : Independent S xs) :
    tot (draws 4 xs) (hits S xs) ≤ (fall 4 xs.length:Int)*120 := by
  rw [← drawLen,← fixedTot]
  exact mono _ _ _ (fun zs _ => hitCap S xs zs n ind)

theorem independent19 (S : Config K) (bad : S.Counter) (xs : List V)
    (n : xs.Nodup) (ind : Independent S xs) : xs.length ≤ 19 := by
  have bound := Int.le_trans (countLower S bad xs n ind) (countUpper S xs n ind)
  have size := n.length_le_of_subset (show xs ⊆ all from fun _ _ => List.mem_finRange _)
  change xs.length ≤ 37 at size
  have check : ∀ i : Fin 38, (fall 5 i.val:Int)*8 ≤ (fall 4 i.val:Int)*120 → i.val ≤ 19 := by decide
  exact check ⟨xs.length,by omega⟩ bound

theorem fullHits (S : Config K) (bad : S.Counter) (xs : List V)
    (n : xs.Nodup) (ind : Independent S xs) (l : xs.length=19)
    (zs : List V) (m : zs ∈ draws 4 xs) : hits S xs zs=120 := by
  let ts := (draws 4 xs).erase zs
  have t := Config.permSum _ _ (hits S xs) (List.perm_cons_erase m)
  change _ = hits S xs zs + tot ts (hits S xs) at t
  have h := countLower S bad xs n ind
  rw [l,t] at h
  have u := mono ts (hits S xs) (fun _ => 120) (fun p _ => hitCap S xs p n ind)
  have len : ts.length=fall 4 19-1 := by unfold ts; rw [List.length_erase_of_mem m,drawLen,l]
  rw [fixedTot,len] at u
  have := hitCap S xs zs n ind
  simp only [fall] at h u
  omega

theorem extend19 (S : Config K) (bad : S.Counter) {xs : List V}
    (n : xs.Nodup) (ind : Independent S xs) (l : xs.length=19)
    {a b c d : V} {r : K} (sub : [a,b,c,d] ⊆ xs) (nd : [a,b,c,d].Nodup)
    (h : S.tri a b c r) : ∃ e ∈ xs, e ∉ [a,b,c,d] ∧ S.tri a d e r := by
  have f := fullHits S bad xs n ind l [a,b,c,d] ((drawMem _ _ _ n).mpr ⟨rfl,nd,sub⟩)
  let ts := (draws 5 xs).filter (testP (fun ys => Inc S ys [a,b,c,d]))
  change (ts.length:Int)=120 at f
  obtain ⟨ys,m⟩ := List.exists_mem_of_length_pos (show 0 < ts.length by omega)
  simp only [ts,List.mem_filter,testP,decide_eq_true_eq,drawMem _ _ _ n] at m
  obtain ⟨⟨len,ny,y⟩,i,j,k,p,e,s,eq,g,u,v⟩ := m
  simp at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  have t := ((S.spec _ _ _ _).mp h).2.symm.trans ((S.spec _ _ _ _).mp u).2
  subst s
  refine ⟨e,y ((g e).mpr (by simp)),?_,v⟩
  intro z
  have w : ys ⊆ [a,b,c,d] := by
    intro x q
    have := (g x).mp q
    simp at this z ⊢
    grind
  have := ny.length_le_of_subset w
  simp [len] at this

#print axioms independent19
#print axioms extend19

def TripleSystem (S : Config K) (xs : List V) (r : K) :=
  ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j →
    ∃ k ∈ xs, S.tri i j k r ∧ ∀ t ∈ xs, S.tri i j t r → t=k

theorem system19 (S : Config K) (bad : S.Counter) {xs : List V}
    (n : xs.Nodup) (ind : Independent S xs) (l : xs.length=19)
    {a b c : V} {r : K} (ma : a ∈ xs) (mb : b ∈ xs) (mc : c ∈ xs)
    (h : S.tri a b c r) : TripleSystem S xs r := by
  have star (u v w : V) (mu : u ∈ xs) (mv : v ∈ xs) (mw : w ∈ xs)
      (z : S.tri u v w r) (d : V) (md : d ∈ xs) (ne : u≠d) :
      ∃ e ∈ xs, S.tri u d e r := by
    by_cases p : d=v
    · subst d; exact ⟨w,mw,z⟩
    by_cases q : d=w
    · subst d; exact ⟨v,mv,swapEdge z⟩
    have g := ((S.spec _ _ _ _).mp z).1
    have sub : [u,v,w,d] ⊆ xs := by intro i m; simp at m; grind
    have nd : [u,v,w,d].Nodup := by unfold Config.good at g; simp; grind
    obtain ⟨e,m,_,t⟩ := extend19 S bad n ind l sub nd z
    exact ⟨e,m,t⟩
  intro i mi j mj ij
  have through : ∃ k ∈ xs, S.tri i j k r := by
    by_cases e : a=i
    · subst i; exact star a b c ma mb mc h j mj ij
    obtain ⟨t,mt,x⟩ := star a b c ma mb mc h i mi e
    exact star i t a mi mt ma (S.rotate x) j mj ij
  obtain ⟨k,mk,u⟩ := through
  exact ⟨k,mk,u,fun t mt v => uniqueThird S ind mt mk v u⟩

theorem palette19 (S : Config K) (bad : S.Counter) (xs : List V)
    (n : xs.Nodup) (ind : Independent S xs) (l : xs.length=19) :
    ∃ rs : List K, rs.Nodup ∧ rs.length=17 ∧
      (∀ r ∈ rs, TripleSystem S xs r) ∧
      ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, ∀ r, S.tri a b c r → r ∈ rs := by
  obtain ⟨a,ma⟩ := List.exists_mem_of_length_pos (show 0<xs.length by omega)
  have la := List.length_erase_of_mem ma
  obtain ⟨b,mb⟩ := List.exists_mem_of_length_pos (show 0<(xs.erase a).length by omega)
  have ⟨ba,bx⟩ := n.mem_erase_iff.mp mb
  let ys := (xs.erase a).erase b
  have mem (c : V) : c ∈ ys ↔ c≠b ∧ c≠a ∧ c ∈ xs := by
    rw [show ys=(xs.erase a).erase b from rfl,(n.erase a).mem_erase_iff,n.mem_erase_iff]
  have atC (c : V) (m : c ∈ ys) : S.tri a b c (S.rad a b c) := by
    obtain ⟨u,v,_⟩ := (mem c).mp m
    exact (S.spec _ _ _ _).mpr ⟨⟨ba.symm,v.symm,u.symm⟩,rfl⟩
  refine ⟨ys.map (S.rad a b),?_,?_,?_,?_⟩
  · rw [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ ((n.erase a).erase b)
    intro c d u v ne e
    have z := atC c u
    rw [e] at z
    exact ne (uniqueThird S ind ((mem c).mp u).2.2 ((mem d).mp v).2.2 z (atC d v))
  · rw [List.length_map]; unfold ys; rw [List.length_erase_of_mem mb]; omega
  · intro r m
    obtain ⟨c,u,rfl⟩ := List.mem_map.mp m
    exact system19 S bad n ind l ma bx ((mem c).mp u).2.2 (atC c u)
  · intro i mi j mj k mk r h
    obtain ⟨c,mc,z,_⟩ := system19 S bad n ind l mi mj mk h a ma b bx ba.symm
    obtain ⟨g,e⟩ := (S.spec _ _ _ _).mp z
    exact List.mem_map.mpr ⟨c,(mem c).mpr ⟨g.2.2.symm,g.2.1.symm,mc⟩,e⟩

#print axioms palette19

def Covers (ps : List Pair) (vs : List V) :=
  ∀ p ∈ ps, p.1 ∈ vs ∨ p.2 ∈ vs

theorem cover18 (S : Config K) (bad : S.Counter) (vs : List V)
    (h : Covers (active S) vs) : 18 ≤ vs.length := by
  let ys := all.filter (fun i => decide (i ∉ vs))
  have n : ys.Nodup := (List.nodup_finRange _).filter _
  have ind : Independent S ys := by
    intro i a j b _ m
    have u : i ∉ vs := of_decide_eq_true (List.mem_filter.mp a).2
    have v : j ∉ vs := of_decide_eq_true (List.mem_filter.mp b).2
    exact (h (i,j) m).elim u v
  have t := independent19 S bad ys n ind
  let zs := all.filter (fun i => decide (i ∈ vs))
  have d : zs.Nodup := (List.nodup_finRange _).filter _
  have sub : zs ⊆ vs := fun i m => of_decide_eq_true (List.mem_filter.mp m).2
  have u := d.length_le_of_subset sub
  have w : zs.length + ys.length=37 := by
    have z := filteredLen all (fun i => decide (i ∈ vs))
    simpa [zs,ys,all] using z
  omega

theorem greedy (ps : List Pair) (s : ps ⊆ pairs) :
    ∃ ms : List Pair, ms ⊆ ps ∧ (ends ms).Nodup ∧ Covers ps (ends ms) := by
  induction ps with
  | nil => exact ⟨[],fun _ m => m,List.nodup_nil,by simp [Covers]⟩
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    have lt : a<b := (pairMem _).mp (s List.mem_cons_self)
    obtain ⟨ms,sub,n,c⟩ := ih (fun _ m => s (List.mem_cons_of_mem _ m))
    by_cases h : a ∈ ends ms ∨ b ∈ ends ms
    · refine ⟨ms,fun _ m => List.mem_cons_of_mem _ (sub m),n,?_⟩
      intro q m
      rcases List.mem_cons.mp m with rfl|u
      · exact h
      · exact c q u
    refine ⟨(a,b)::ms,?_,?_,?_⟩
    · intro q m
      rcases List.mem_cons.mp m with rfl|u
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (sub u)
    · simp [ends,n,Fin.ne_of_lt lt]; grind
    · intro q m
      rcases List.mem_cons.mp m with rfl|u
      · simp [ends]
      · have := c q u
        simp [ends]; grind

theorem matching9 (S : Config K) (bad : S.Counter) :
    ∃ ms : List Pair, ms ⊆ active S ∧ (ends ms).Nodup ∧ 9 ≤ ms.length := by
  obtain ⟨ms,sub,n,c⟩ := greedy (active S) (fun _ m => (List.mem_filter.mp m).1)
  have := cover18 S bad _ c
  rw [endsLen] at this
  exact ⟨ms,sub,n,by omega⟩

#print axioms cover18
#print axioms matching9
end IndependentStudy
end
end Sites827.Rect
namespace Sites827.Rect
open Plane827 HullLoss827 Lean.Grind
noncomputable section
open Classical
set_option maxHeartbeats 1400000
variable {K : Type} [Field K] [IsCharP K 0]
namespace Apex
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

abbrev Mask := V → Bool
def sg (b : Bool) (x : K) := if b then -x else x
def D (S : Config K) (f : Mask) (a b c : V) :=
  sg (f a) (sg (f b) (sg (f c) (area (S.pt a) (S.pt b) (S.pt c))))

def Front (S : Config K) (xs : List V) (f : Mask) (a b : V) :=
  a ∈ xs ∧ b ∈ xs ∧ a ≠ b ∧ ∀ c ∈ xs, c≠a → c≠b → 0 < D S f a b c

variable (S : Config K) (f : Mask)
section
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem cyc (a b c : V) : D S f a b c = D S f b c a := by
  unfold D sg area; grind
theorem rev (a b c : V) : D S f a b c = - D S f b a c := by
  unfold D sg area; grind
theorem dn {a b c : V} (x : a≠b) (y : a≠c) (z : b≠c) : D S f a b c ≠ 0 := by
  have n := S.general a b c x y z
  unfold noncol at n; unfold D sg area; grind
theorem prodD (i a b c d : V) :
    D S f i a c * D S f i b d = D S f i a b * D S f i c d + D S f i a d * D S f i b c := by
  have eq (x y z : V) : D S f x y z = (sg (f x) (1:K)) * sg (f y) 1 * sg (f z) 1 *
      area (S.pt x) (S.pt y) (S.pt z) := by unfold D sg; grind
  simp only [eq]
  unfold area
  grind
end

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem swapLast (a b c : V) : D S f a b c = -D S f a c b := by
  rw [cyc S f a b c,rev S f b c a,cyc S f a c b]

theorem uniqueOut {xs : List V} {i j k : V} (h : Front S xs f i j) (g : Front S xs f i k) : j=k := by
  apply Classical.byContradiction; intro ne
  have a := h.2.2.2 _ g.2.1 g.2.2.1.symm (Ne.symm ne)
  have b := g.2.2.2 _ h.2.1 h.2.2.1.symm ne
  rw [swapLast] at a
  grind

theorem uniqueIn {xs : List V} {i j k : V} (h : Front S xs f j i) (g : Front S xs f k i) : j=k := by
  apply Classical.byContradiction; intro ne
  have a := h.2.2.2 _ g.1 (Ne.symm ne) g.2.2.1
  have b := g.2.2.2 _ h.1 ne h.2.2.1
  rw [cyc] at a
  rw [rev S f i k j] at a
  grind

theorem transD {i j a b c : V} (ja : 0 < D S f i j a) (jb : 0 < D S f i j b)
    (jc : 0 < D S f i j c) (ab : 0 < D S f i a b) (bc : 0 < D S f i b c) :
    0 < D S f i a c := by
  have h := prodD S f i j a b c
  have pos : 0 < D S f i j a * D S f i b c := OrderedRing.mul_pos ja bc
  have pos' : 0 < D S f i j c * D S f i a b := OrderedRing.mul_pos jc ab
  have := OrderedRing.mul_pos_iff.mp (show 0 < D S f i j b * D S f i a c by grind)
  grind

theorem lastOf (R : V → V → Prop) (xs : List V) (ne : xs ≠ [])
    (comp : ∀ a ∈ xs, ∀ b ∈ xs, a≠b → R a b ∨ R b a)
    (tr : ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, R a b → R b c → R a c) :
    ∃ c ∈ xs, ∀ a ∈ xs, a ≠ c → R a c := by
  induction xs with
  | nil => contradiction
  | cons i xs ih =>
    by_cases h : xs=[]
    · subst xs; simp
    have m (a : V) (x : a ∈ xs) := List.mem_cons_of_mem i x
    obtain ⟨j,u,v⟩ := ih h (fun a x b y => comp a (m _ x) b (m _ y))
      (fun a x b y c z => tr a (m _ x) b (m _ y) c (m _ z))
    by_cases t : R j i
    · refine ⟨i,List.mem_cons_self,?_⟩
      intro a x ai
      have ax := (List.mem_cons.mp x).resolve_left ai
      by_cases e : a=j
      · exact e.symm ▸ t
      exact tr _ x _ (m _ u) _ List.mem_cons_self (v a ax e) t
    refine ⟨j,m _ u,?_⟩
    intro a x aj
    rcases List.mem_cons.mp x with rfl|ax
    · exact (comp _ x _ (m _ u) aj).resolve_right t
    exact v _ ax aj

theorem before {xs : List V} (l : 3 ≤ xs.length) (n : xs.Nodup)
    {i j : V} (h : Front S xs f i j) : ∃ k, Front S xs f k i ∧ k≠j := by
  let ys := (xs.erase i).erase j
  have m (a : V) : a ∈ ys ↔ a≠j ∧ a≠i ∧ a ∈ xs := by
    unfold ys; rw [(n.erase i).mem_erase_iff,n.mem_erase_iff]
  have z : ys ≠ [] := by
    have u := List.length_erase_of_mem h.1
    have v := List.length_erase_of_mem (n.mem_erase_iff.mpr ⟨h.2.2.1.symm,h.2.1⟩)
    intro e; unfold ys at e; rw [e] at v; simp at v; omega
  have pos (a : V) (u : a ∈ ys) : 0 < D S f i j a := by
    obtain ⟨x,y,t⟩ := (m a).mp u; exact h.2.2.2 _ t y x
  obtain ⟨k,mk,w⟩ := lastOf (fun a b => 0 < D S f i a b) ys z (by
    intro a ma b mb ab
    have := dn S f ((m a).mp ma).2.1.symm ((m b).mp mb).2.1.symm ab
    have := swapLast S f i a b
    grind) (fun a x b y c v => transD S f (pos a x) (pos b y) (pos c v))
  obtain ⟨kj,ki,kx⟩ := (m _).mp mk
  refine ⟨k,⟨kx,h.1,ki,?_⟩,kj⟩
  intro a ax ak ai
  rw [cyc]
  by_cases e : a=j
  · subst a; exact pos k mk
  exact w a ((m a).mpr ⟨e,ai,ax⟩) ak

def Good (S : Config K) (xs : List V) (r : K) (f : Mask) (i : V) :=
  ∃ j, Front S xs f i j ∧ ¬∃ k, S.tri i j k r ∧ Front S xs f k i ∧ ¬Front S xs f j k

open IndependentStudy
variable {xs : List V} {r : K}
theorem corner (_sys : TripleSystem S xs r) {i j k : V} (a : Front S xs f i j) (b : Front S xs f j k)
    (no : ¬Good S xs r f j) : S.tri i j k r ∧ ¬Front S xs f k i := by
  have t : ∃ p, S.tri j k p r ∧ Front S xs f p j ∧ ¬Front S xs f k p := by
    exact Classical.byContradiction (fun h => no ⟨k,b,h⟩)
  obtain ⟨p,h,g,z⟩ := t
  have := uniqueIn S f a g
  subst p
  exact ⟨S.rotate (S.rotate h),z⟩

theorem step (sys : TripleSystem S xs r) {i j k l : V} (a : Front S xs f i j)
    (b : Front S xs f j k) (c : Front S xs f k l) :
    Good S xs r f j ∨ Good S xs r f k := by
  apply Classical.byContradiction; intro no
  obtain ⟨u,v⟩ := corner S f sys a b (fun t => no (.inl t))
  have w := (corner S f sys b c (fun t => no (.inr t))).1
  obtain ⟨p,_,_,one⟩ := sys j b.1 k b.2.1 b.2.2.1
  have e := (one i a.1 (S.rotate u)).trans (one l c.2.1 w).symm
  subst l
  exact v c

theorem threeGood (sys : TripleSystem S xs r) (l : 3 ≤ xs.length) (n : xs.Nodup)
    {i j : V} (a : Front S xs f i j) : 3 ≤ size (Good S xs r f) xs := by
  obtain ⟨k,b,kj⟩ := before S f l n a
  obtain ⟨t,c,ti⟩ := before S f l n b
  have start : ∃ u v, Front S xs f u v ∧ Good S xs r f v := by
    rcases step S f sys c b a with h|h
    · exact ⟨t,k,c,h⟩
    · exact ⟨k,i,b,h⟩
  obtain ⟨p,q,pq,gq⟩ := start
  obtain ⟨s,sp,sq⟩ := before S f l n pq
  obtain ⟨u,us,up⟩ := before S f l n sp
  obtain ⟨v,vu,vs⟩ := before S f l n us
  obtain ⟨w,wv,wu⟩ := before S f l n vu
  have hit {x y : V} (mx : x ∈ xs) (my : y ∈ xs) (gx : Good S xs r f x)
      (gy : Good S xs r f y) (xy : x≠y) (xq : x≠q) (yq : y≠q) :
      3 ≤ size (Good S xs r f) xs := by
    have nd : [x,y,q].Nodup := by simp [xy,xq,yq]
    apply nd.length_le_of_subset
    intro z m
    apply List.mem_filter.mpr
    simp only [decide_eq_true_eq]
    have := pq.2.1
    simp at m; grind
  have sq' := sp.2.2.1
  have pq' := pq.2.2.1
  have us' := us.2.2.1
  have vu' := vu.2.2.1
  by_cases gp : Good S xs r f p
  · rcases step S f sys vu us sp with gu|gs
    · by_cases eq : u=q
      · subst u
        have gs : Good S xs r f s := by
          apply Classical.byContradiction; intro no
          exact (corner S f sys us sp no).2 pq
        exact hit sp.1 pq.1 gs gp sq' sq pq'
      exact hit us.1 pq.1 gu gp up eq pq'
    exact hit sp.1 pq.1 gs gp sq' sq pq'
  have gs := (step S f sys us sp pq).resolve_right gp
  have uq : u≠q := by
    rintro rfl
    exact (corner S f sys sp pq gp).2 us
  rcases step S f sys wv vu us with gv|gu
  · by_cases e : v=q
    · subst v
      have z := (corner S f sys sp pq gp).1
      by_cases gu : Good S xs r f u
      · exact hit us.1 sp.1 gu gs us' uq sq
      have z' := (corner S f sys vu us gu).1
      obtain ⟨t',_,_,one'⟩ := sys s sp.1 q pq.2.1 sq
      have eq := (one' p pq.1 (swapEdge z)).trans (one' u us.1 (S.rotate (S.rotate z'))).symm
      exact False.elim (up eq.symm)
    exact hit vu.1 sp.1 gv gs vs e sq
  exact hit us.1 sp.1 gu gs us' uq sq

def negB (x : K) := decide (x<0)
theorem negD (a b c : V) (x : a≠b) (y : a≠c) (z : b≠c) :
    negB (D S f a b c) = (f a ^^ f b ^^ f c ^^ negB (area (S.pt a) (S.pt b) (S.pt c))) := by
  have n : area (S.pt a) (S.pt b) (S.pt c) ≠ 0 := by
    have := S.general a b c x y z; unfold noncol at this; unfold area; grind
  unfold D sg negB
  cases h : f a <;> cases u : f b <;> cases v : f c <;> simp <;> grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [IsCharP K 0] in
theorem centerSq {a b o : Pt K} {s : K} (x : d a o=s) (y : d b o=s) :
    4*area a b o ^ 2 = d a b * (4*s-d a b) := by
  unfold area d at *
  grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [IsCharP K 0] in
theorem powerId {a b o v x : Pt K} {s t : K} (u : d a o=s) (w : d b o=s)
    (h : on3 a b x v t) :
    (d x o-s)*d a b = 2*area a b x*(area a b v-area a b o) := by
  unfold on3 d at h
  unfold area d at *
  grind

theorem powerSign {a b o v x : Pt K} {s t : K} (u : d a o=s) (w : d b o=s)
    (h : on3 a b x v t) (lt : t<s) (pos : 0<d a b) (n : area a b x≠0) :
    (negB (area a b x) ^^ negB (area a b o)) = decide (0 < d x o-s) := by
  have a1 := centerSq u w
  have a2 := centerSq h.1 h.2.1
  have q := powerId u w h
  have p := OrderedRing.mul_pos pos (show 0<s-t by grind)
  have ss : 0 < (area a b o-area a b v)*(area a b o+area a b v) := by grind
  have zz := OrderedRing.mul_pos_iff.mp ss
  have z : 0<d x o-s ↔ 0<area a b x*(area a b v-area a b o) := by
    have := OrderedRing.mul_pos_iff (a:=d x o-s) (b:=d a b)
    grind
  rw [propext z,propext OrderedRing.mul_pos_iff]
  unfold negB
  apply Bool.eq_iff_iff.mpr
  simp; grind

def Maximal (S : Config K) (xs : List V) (r : K) :=
  ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, ∀ t, S.tri a b c t → t ≤ r

theorem sideSign (sys : TripleSystem S xs r) (mx : Maximal S xs r)
    {i j k x : V} {o : Pt K} (mi : i ∈ xs) (mj : j ∈ xs) (mk : k ∈ xs)
    (t : S.tri i j k r) (u : d (S.pt i) o=r) (w : d (S.pt j) o=r)
    (m : x ∈ xs) (xi : x≠i) (xj : x≠j) (xk : x≠k) :
    (negB (area (S.pt i) (S.pt j) (S.pt x)) ^^ negB (area (S.pt i) (S.pt j) o)) =
      decide (0 < d (S.pt x) o-r) := by
  have ij := ((S.spec _ _ _ _).mp t).1.1
  obtain ⟨s,h⟩ := S.existence i j x ⟨ij,xi.symm,xj.symm⟩
  have lt : s<r := by
    have := mx i mi j mj x m s h
    have ne : s ≠ r := by
      rintro rfl
      obtain ⟨a,_,_,one⟩ := sys i mi j mj ij
      exact xk ((one x m h).trans (one k mk t).symm)
    grind
  obtain ⟨v,hv⟩ := h.2.2.2.2.2.2
  have pos := distPositive _ _ (fun e => ij (S.inj e))
  apply powerSign u w hv lt pos
  have := S.general i j x ij xi.symm xj.symm
  unfold noncol at this; unfold area; grind

theorem bits : ∀ a b c d : Bool, ∃ i j : Bool, ∀ k x y z w p : Bool,
    (i ^^ j ^^ k ^^ a)=false → (x ^^ b)=p → (y ^^ c)=p → (z ^^ d)=p →
    (i ^^ j ^^ w ^^ x)=false → (k ^^ i ^^ w ^^ y)=false ∧ (j ^^ k ^^ w ^^ z)=true := by
  intro a b c d
  refine ⟨a ^^ b ^^ c, !(a ^^ b ^^ d),?_⟩
  intro k x y z w p h u v t e
  have R (u v : Bool) : (u ^^ v) = (if u then !v else v) := by cases u <;> cases v <;> rfl
  simp only [R] at *
  grind

theorem lost (sys : TripleSystem S xs r) (mx : Maximal S xs r)
    (n : xs.Nodup) (l : 4 ≤ xs.length) {i j : V} (mi : i ∈ xs) (mj : j ∈ xs) (ij : i≠j) :
    ∃ a b : Bool, ∀ g : Mask, g i=a → g j=b → Front S xs g i j → ¬Good S xs r g i := by
  obtain ⟨k,mk,t,_⟩ := sys i mi j mj ij
  obtain ⟨o,u,v,w⟩ := t.2.2.2.2.2.2
  obtain ⟨_,ik,jk⟩ := ((S.spec _ _ _ _).mp t).1
  obtain ⟨a,b,H⟩ := bits (negB (area (S.pt i) (S.pt j) (S.pt k)))
    (negB (area (S.pt i) (S.pt j) o)) (negB (area (S.pt k) (S.pt i) o))
    (negB (area (S.pt j) (S.pt k) o))
  refine ⟨a,b,?_⟩
  intro g gi gj h good
  subst a b
  have pos := h.2.2.2 k mk ik.symm jk.symm
  have e : negB (D S g i j k)=false := by unfold negB; simp; grind
  rw [negD _ _ _ _ _ ij ik jk] at e
  have sign (x : V) (m : x ∈ xs) (xi : x≠i) (xj : x≠j) (xk : x≠k) :
      0<D S g k i x ∧ D S g j k x < 0 := by
    have p := h.2.2.2 x m xi xj
    have q : negB (D S g i j x)=false := by unfold negB; simp; grind
    rw [negD _ _ _ _ _ ij xi.symm xj.symm] at q
    have z := H _ _ _ _ _ _ e (sideSign S sys mx mi mj mk t u v m xi xj xk)
      (sideSign S sys mx mk mi mj (S.rotate (S.rotate t)) w u m xk xi xj)
      (sideSign S sys mx mj mk mi (S.rotate t) v w m xj xk xi) q
    rw [← negD S g k i x ik.symm xk.symm xi.symm,← negD S g j k x jk xj.symm xk.symm] at z
    have := dn S g ik.symm xk.symm xi.symm
    unfold negB at z; simp at z; grind
  have ki : Front S xs g k i := by
    refine ⟨mk,mi,ik.symm,?_⟩
    intro x m xk xi
    by_cases q : x=j
    · subst x; rw [cyc]; exact pos
    exact (sign x m xi q xk).1
  have no : ¬Front S xs g j k := by
    intro z
    have sub : xs ⊆ [i,j,k] := by
      intro x m
      apply Classical.byContradiction
      intro q
      simp at q
      have := (sign x m q.1 q.2.1 q.2.2).2
      have := z.2.2.2 x m q.2.1 q.2.2
      grind
    have := n.length_le_of_subset sub
    simp at this; omega
  obtain ⟨j',h',no'⟩ := good
  have := uniqueOut S g h h'
  subst j'
  exact no' ⟨k,t,ki,no⟩
#print axioms lost
end Apex
end
end Sites827.Rect
namespace Sites827.Rect
open Plane827 HullLoss827 Lean.Grind
noncomputable section
open Classical
set_option maxHeartbeats 1400000
variable {K : Type} [Field K] [IsCharP K 0]
namespace Apex
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
open IndependentStudy
def put (f : Mask) (i : V) (b : Bool) : Mask := fun j => if j=i then b else f j
def masks : List V → List Mask
  | [] => [fun _ => false]
  | i::xs => (masks xs).flatMap (fun f => [put f i false,put f i true])

theorem maskMem (xs : List V) (f : Mask) : f ∈ masks xs ↔ ∀ i, i ∉ xs → f i=false := by
  induction xs generalizing f with
  | nil =>
    simp only [masks,List.mem_singleton,List.not_mem_nil,not_false_eq_true,true_implies]
    exact ⟨fun h i => congrFun h i,fun h => funext h⟩
  | cons i xs ih =>
    simp only [masks,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false,ih]
    constructor
    · rintro ⟨g,h,rfl|rfl⟩ j n <;> simp [put] <;> grind
    · intro h
      refine ⟨put f i false,?_,?_⟩
      · intro j n; unfold put; split <;> grind
      cases u : f i
      · left; funext j; unfold put; grind
      · right; funext j; unfold put; grind

theorem maskND (xs : List V) (n : xs.Nodup) : (masks xs).Nodup := by
  induction xs with
  | nil => simp [masks]
  | cons i xs ih =>
    obtain ⟨z,d⟩ := List.nodup_cons.mp n
    have aux (ys : List Mask) (nd : ys.Nodup) (sub : ys ⊆ masks xs) :
        (ys.flatMap (fun f => [put f i false,put f i true])).Nodup := by
      induction ys with
      | nil => exact List.nodup_nil
      | cons f ys r =>
        obtain ⟨u,v⟩ := List.nodup_cons.mp nd
        rw [List.flatMap_cons,List.nodup_append]
        refine ⟨?_,r v (fun _ m => sub (List.mem_cons_of_mem _ m)),?_⟩
        · have e : put f i false ≠ put f i true := by
            intro eq; have := congrFun eq i; simp [put] at this
          simp [e]
        rintro t mt _ mv rfl
        obtain ⟨g,mg,b⟩ := List.mem_flatMap.mp mv
        have a1 := (maskMem _ _).mp (sub List.mem_cons_self) i z
        have a2 := (maskMem _ _).mp (sub (List.mem_cons_of_mem _ mg)) i z
        have eq : f=g := by
          funext j
          by_cases h : j=i
          · grind
          simp at mt b
          rcases mt with rfl|rfl <;> rcases b with b|b <;>
            simpa [put,h] using congrFun b j
        exact u (eq.symm ▸ mg)
    exact aux _ (ih d) (fun _ m => m)

def wt (p : Prop) : Int := if p then 1 else 0
theorem tally {α : Type} (xs : List α) (P : α → Prop) :
    tot xs (fun x => wt (P x)) = ((xs.filter (testP P)).length:Int) := (numTot xs P).symm

theorem maskSum (xs : List V) (i : V) (F : Mask → Int) :
    tot (masks (i::xs)) F =
    tot (masks xs) (fun f => F (put f i false) + F (put f i true)) := by
  rw [masks]
  generalize masks xs = ys
  induction ys with
  | nil => rfl
  | cons a ys ih => simp only [List.flatMap_cons,List.cons_append,List.nil_append,tot,
      List.map_cons,List.sum_cons] at ih ⊢; omega

variable (S : Config K)
def Live (S : Config K) (xs : List V) (f : Mask) := ∃ i j, Front S xs f i j
def count (S : Config K) (xs : List V) := tot (masks xs) (fun f => wt (Live S xs f))

theorem liftFront (xs : List V) (i : V) (z : i ∉ xs) (f : Mask) (h : Live S xs f) :
    Live S (i::xs) (put f i false) ∨ Live S (i::xs) (put f i true) := by
  obtain ⟨a,b,u,v,ab,p⟩ := h
  have ai : a≠i := by grind
  have bi : b≠i := by grind
  have t (r : Bool) (x : 0 < D S (put f i r) a b i) : Live S (i::xs) (put f i r) := by
    refine ⟨a,b,List.mem_cons_of_mem _ u,List.mem_cons_of_mem _ v,ab,?_⟩
    intro c m ca cb
    rcases List.mem_cons.mp m with rfl|q
    · exact x
    have ci : c≠i := by grind
    simpa [D,put,ai,bi,ci] using p c q ca cb
  have y := dn S (put f i false) ab ai bi
  have e : D S (put f i true) a b i = -D S (put f i false) a b i := by
    simp [D,sg,put,ai,bi]; grind
  by_cases k : 0 < D S (put f i false) a b i
  · exact .inl (t _ k)
  exact .inr (t _ (by grind))

def bonus (S : Config K) (xs : List V) (i j : V) (f : Mask) :=
  Front S (i::xs) (put f i false) i j

omit [IsCharP K 0] in
theorem bonusTwo (xs : List V) {i j : V} (z : i ∉ xs) (m : j ∈ xs) :
    2 ≤ tot (masks xs) (fun f => wt (bonus S xs i j f)) := by
  have ij : i≠j := by grind
  let g := fun (b : Bool) (x : V) => if x=j then b else
    if x ∈ xs then negB (sg b (area (S.pt i) (S.pt j) (S.pt x))) else false
  let P := bonus S xs i j
  have ok (b : Bool) : g b ∈ (masks xs).filter (testP P) := by
    simp only [List.mem_filter,testP,decide_eq_true_eq,maskMem]
    constructor
    · intro x n; simp [g,n,show x≠j by grind]
    refine ⟨List.mem_cons_self,List.mem_cons_of_mem _ m,ij,?_⟩
    intro x h xi xj
    have q := (List.mem_cons.mp h).resolve_left xi
    have nz : area (S.pt i) (S.pt j) (S.pt x) ≠ 0 := by
      have := S.general i j x ij xi.symm xj.symm
      unfold noncol at this; unfold area; grind
    simp [D,put,g,xi,xj,q,ij.symm,negB,sg]
    split <;> grind
  have ne : g false ≠ g true := by
    intro e; have := congrFun e j; simp [g] at this
  have n : [g false,g true].Nodup := by simp [ne]
  have sub : [g false,g true] ⊆ (masks xs).filter (testP P) := by
    intro f h; simp at h; rcases h with rfl|rfl <;> apply ok
  have h := n.length_le_of_subset sub
  rw [tally]
  exact Int.ofNat_le.mpr h

theorem firstBonus (xs : List V) (n : xs.Nodup) (i : V) (z : i ∉ xs) (f : Mask) :
    wt (Live S xs f) + tot xs (fun j => wt (bonus S xs i j f)) ≤
    wt (Live S (i::xs) (put f i false)) + wt (Live S (i::xs) (put f i true)) := by
  rw [tally]
  let P := fun j => bonus S xs i j f
  let ys := xs.filter (testP P)
  change wt _ + (ys.length:Int) ≤ _
  by_cases e : ys=[]
  · have := liftFront S xs i z f
    rw [e]; unfold wt; simp only [List.length_nil]; split <;> split <;> split <;> grind
  obtain ⟨j,m⟩ := List.exists_mem_of_ne_nil ys e
  have mem (k : V) (h : k ∈ ys) : Front S (i::xs) (put f i false) i k :=
    of_decide_eq_true (List.mem_filter.mp h).2
  have b := mem _ m
  have sub : ys ⊆ [j] := fun k h => List.mem_singleton.mpr (uniqueOut S _ (mem _ h) b)
  have l := List.Nodup.length_le_of_subset (n.filter _) sub
  have a : Live S (i::xs) (put f i false) := ⟨i,j,b⟩
  have c : Live S (i::xs) (put f i true) := by
    refine ⟨j,i,b.2.1,b.1,b.2.2.1.symm,?_⟩
    intro k h kj ki
    have p := b.2.2.2 k h ki kj
    rw [rev]
    simp [D,put,sg,ki,b.2.2.1.symm] at p ⊢
    grind
  unfold wt
  rw [if_pos a,if_pos c]
  simp only [List.length_singleton] at l
  change ys.length ≤ 1 at l
  split <;> omega

theorem growth (xs : List V) (n : xs.Nodup) (i : V) (z : i ∉ xs) :
    count S xs + (xs.length:Int)*2 ≤ count S (i::xs) := by
  let B := fun f j => wt (bonus S xs i j f)
  have low : (xs.length:Int)*2 ≤ tot (masks xs) (fun f => tot xs (B f)) := by
    rw [exchange,← fixedTot]
    exact mono _ _ _ (fun j m => bonusTwo S xs z m)
  have w := mono (masks xs) _ _ (fun f _ => firstBonus S xs n i z f)
  rw [addTotals] at w
  unfold count
  rw [maskSum]
  exact Int.le_trans (Int.add_le_add_left low _) w

theorem lower (xs : List V) (n : xs.Nodup) (l : 2 ≤ xs.length) :
    (xs.length:Int)*((xs.length:Int)-1)+2 ≤ count S xs := by
  induction xs with
  | nil => simp at l
  | cons i xs ih =>
    obtain ⟨z,d⟩ := List.nodup_cons.mp n
    by_cases b : 2 ≤ xs.length
    · have h := growth S xs d i z
      have := ih d b
      simp only [List.length_cons,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul,
        Int.mul_add,Int.mul_sub,Int.mul_one] at this ⊢
      omega
    cases xs with
    | nil => simp at l
    | cons j ys =>
      have e : ys=[] := by apply List.eq_nil_of_length_eq_zero; simp only [List.length_cons] at b; omega
      subst ys
      have ij : i≠j := by simpa using z
      have a (g : Mask) : Live S [i,j] g := by
        exact ⟨i,j,by simp,by simp,ij,by intro k m; simp at m; grind⟩
      simp [count,masks,tot,wt,a]

def prize (S : Config K) (xs : List V) (r : K) (i j : V) (g : Mask) :=
  Front S xs g i j ∧ Good S xs r g i

variable {xs : List V} {r : K}
theorem atMostThree (sys : TripleSystem S xs r) (mx : Maximal S xs r)
    (n : xs.Nodup) (l : 4 ≤ xs.length) {i j : V} (mi : i ∈ xs) (mj : j ∈ xs) (ij : i≠j) :
    tot (masks xs) (fun g => wt (prize S xs r i j g)) ≤ 3 := by
  obtain ⟨a,b,no⟩ := lost S sys mx n l mi mj ij
  let ys := (masks xs).filter (testP (prize S xs r i j))
  let code := fun g : Mask => (g i,g j)
  have info (g : Mask) (m : g ∈ ys) : (∀ x, x ∉ xs → g x=false) ∧
      Front S xs g i j ∧ Good S xs r g i := by
    simpa only [ys,List.mem_filter,testP,decide_eq_true_eq,maskMem] using! m
  have nd : ys.Nodup := (maskND xs n).filter _
  have un : (ys.map code).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ nd
    intro g h mg mh ne e
    have ⟨gi,gj⟩ := Prod.mk.inj e
    apply ne
    funext x
    obtain ⟨og,u,_⟩ := info g mg
    obtain ⟨oh,v,_⟩ := info h mh
    by_cases m : x ∈ xs
    · by_cases s : x=i ∨ x=j
      · grind
      have xi : x≠i := by grind
      have xj : x≠j := by grind
      have p := u.2.2.2 x m xi xj
      have q := v.2.2.2 x m xi xj
      unfold D at p q
      rw [gi,gj] at p
      unfold sg at p q
      grind
    exact (og x m).trans (oh x m).symm
  have sub : ys.map code ⊆ [(!a,b),(a,!b),(!a,!b)] := by
    intro c m
    obtain ⟨g,mg,rfl⟩ := List.mem_map.mp m
    have z := info g mg
    have q : ¬(g i=a ∧ g j=b) := fun h => no g h.1 h.2 z.2.1 z.2.2
    simp [code]; cases a <;> cases b <;> cases u : g i <;> cases v : g j <;> simp_all only [Bool.not_true,Bool.not_false] <;> grind
  have bound := un.length_le_of_subset sub
  rw [List.length_map] at bound
  rw [tally]
  exact Int.ofNat_le.mpr bound

theorem rowBound (sys : TripleSystem S xs r) (mx : Maximal S xs r)
    (n : xs.Nodup) (l : 4 ≤ xs.length) (i : V) (mi : i ∈ xs) :
    tot (masks xs) (fun g => wt (Good S xs r g i)) ≤ ((xs.length:Int)-1)*3 := by
  let F := fun g j => wt (prize S xs r i j g)
  have a : tot (masks xs) (fun g => wt (Good S xs r g i)) ≤
      tot (masks xs) (fun g => tot (xs.erase i) (F g)) := by
    apply mono
    intro g _
    unfold F
    rw [tally]
    unfold wt
    split
    next t =>
      obtain ⟨j,h,_⟩ := t
      have m : j ∈ (xs.erase i).filter (testP (prize S xs r i · g)) := by
        simp only [List.mem_filter,testP,decide_eq_true_eq]
        exact ⟨n.mem_erase_iff.mpr ⟨h.2.2.1.symm,h.2.1⟩,h,by exact ⟨j,h,by assumption⟩⟩
      exact Int.ofNat_le.mpr (List.length_pos_of_mem m)
    omega
  rw [exchange] at a
  have u := mono (xs.erase i) (fun j => tot (masks xs) (fun g => F g j)) (fun _ => 3)
    (fun j m => atMostThree S sys mx n l mi (n.mem_erase_iff.mp m).2 (n.mem_erase_iff.mp m).1.symm)
  rw [fixedTot,List.length_erase_of_mem mi] at u
  omega

theorem noMaximumSystem (sys : TripleSystem S xs r) (mx : Maximal S xs r)
    (n : xs.Nodup) (l : 4 ≤ xs.length) : False := by
  let W := fun g i => wt (Good S xs r g i)
  have a : 3*count S xs ≤ tot (masks xs) (fun g => tot xs (W g)) := by
    unfold count
    rw [← scale]
    apply mono
    intro g _
    unfold W
    rw [tally]
    change 3*wt (Live S xs g) ≤ (size (Good S xs r g) xs:Int)
    unfold wt
    split
    next t =>
      obtain ⟨i,j,h⟩ := t
      have := threeGood S g sys (by omega) n h
      omega
    omega
  rw [exchange] at a
  have b := mono xs (fun i => tot (masks xs) (fun g => W g i))
    (fun _ => ((xs.length:Int)-1)*3) (rowBound S sys mx n l)
  rw [fixedTot,← Int.mul_assoc] at b
  have := lower S xs n (by omega)
  omega

omit [IsCharP K 0] in
theorem maxIn (ts : List K) (ne : ts≠[]) : ∃ t ∈ ts, ∀ s ∈ ts, s≤t := by
  induction ts with
  | nil => contradiction
  | cons a xs ih =>
    by_cases h : xs=[]
    · subst xs; simp
    obtain ⟨b,m,u⟩ := ih h
    by_cases v : a≤b
    · exact ⟨b,List.mem_cons_of_mem _ m,by intro i q; rcases List.mem_cons.mp q with rfl|e; assumption; exact u _ e⟩
    refine ⟨a,List.mem_cons_self,?_⟩
    intro i q
    rcases List.mem_cons.mp q with rfl|e
    · grind
    have := u i e; grind

theorem independent18 (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs) :
    xs.length ≤ 18 := by
  have h := independent19 S bad xs n ind
  apply Nat.le_of_not_gt
  intro l
  obtain ⟨ts,_,len,p,q⟩ := palette19 S bad xs n ind (by omega)
  obtain ⟨r,m,t⟩ := maxIn ts (by intro e; simp [e] at len)
  exact noMaximumSystem S (p r m) (fun i a j b k c u z => t u (q i a j b k c u z)) n (by omega)

#print axioms noMaximumSystem
#print axioms independent18
theorem cover19 (S : Config K) (bad : S.Counter) (vs : List V)
    (h : Covers (active S) vs) : 19 ≤ vs.length := by
  let ys := all.filter (fun i => decide (i ∉ vs))
  have n : ys.Nodup := (List.nodup_finRange _).filter _
  have ind : Independent S ys := by
    intro i a j b _ m
    have u : i ∉ vs := of_decide_eq_true (List.mem_filter.mp a).2
    have v : j ∉ vs := of_decide_eq_true (List.mem_filter.mp b).2
    exact (h (i,j) m).elim u v
  have t := independent18 S bad n ind
  let zs := all.filter (fun i => decide (i ∈ vs))
  have d : zs.Nodup := (List.nodup_finRange _).filter _
  have sub : zs ⊆ vs := fun i m => of_decide_eq_true (List.mem_filter.mp m).2
  have u := d.length_le_of_subset sub
  have w : zs.length + ys.length=37 := by
    have z := filteredLen all (fun i => decide (i ∈ vs))
    simpa [zs,ys,all] using z
  omega

theorem matching10 (S : Config K) (bad : S.Counter) :
    ∃ ms : List Pair, ms ⊆ active S ∧ (ends ms).Nodup ∧ 10 ≤ ms.length := by
  obtain ⟨ms,sub,n,c⟩ := greedy (active S) (fun _ m => (List.mem_filter.mp m).1)
  have := cover19 S bad _ c
  rw [endsLen] at this
  exact ⟨ms,sub,n,by omega⟩

#print axioms cover19
#print axioms matching10
end Apex
end
end Sites827.Rect
namespace Sites827.Rect
open Plane827 HullLoss827 Lean.Grind
noncomputable section
open Classical
set_option maxHeartbeats 1400000
variable {K : Type} [Field K] [IsCharP K 0]
namespace Leave
open IndependentStudy Apex

def has (S : Config K) (xs : List V) (r : K) (a b : V) :=
  ∃ c ∈ xs, S.tri a b c r

variable (S : Config K) {xs : List V} {r : K}

omit [IsCharP K 0] in
theorem hasSym {a b : V} (h : has S xs r a b) : has S xs r b a := by
  obtain ⟨c,m,t⟩ := h
  exact ⟨c,m,swapEdge (S.rotate t)⟩

theorem singleCount {α : Type} (ts : List α) (n : ts.Nodup) (P : α → Prop)
    (u : ∀ i ∈ ts, ∀ j ∈ ts, P i → P j → i=j) :
    tot ts (fun i => wt (P i)) = wt (∃ i ∈ ts, P i) := by
  rw [tally]
  let ys := ts.filter (testP P)
  have m (i : α) : i ∈ ys ↔ i ∈ ts ∧ P i := by simp [ys,testP]
  change (ys.length:Int)=_
  by_cases z : ∃ i ∈ ts, P i
  · obtain ⟨i,a,b⟩ := z
    have d : ys.Nodup := n.filter _
    have sub : ys ⊆ [i] := by
      intro j h
      obtain ⟨c,e⟩ := (m j).mp h
      exact List.mem_singleton.mpr (u j c i a e b)
    have h := d.length_le_of_subset sub
    have p := List.length_pos_of_mem ((m i).mpr ⟨a,b⟩)
    unfold wt; rw [if_pos (show ∃ i ∈ ts, P i from ⟨i,a,b⟩)]
    simp only [List.length_singleton] at h; omega
  · have e := List.eq_nil_iff_forall_not_mem.mpr (show ∀ i, i ∉ ys by
      intro i h; exact z ⟨i,(m i).mp h⟩)
    simp [e,wt,z]

theorem eraseTot {α : Type} [DecidableEq α] (ts : List α) (F : α → Int) {i : α} (m : i ∈ ts) :
    tot ts F = F i + tot (ts.erase i) F :=
  Config.permSum _ _ _ (List.perm_cons_erase m)

theorem weightSize (P : V → Prop) (xs : List V) :
    tot xs (fun i => wt (P i))=(size P xs:Int) := tally _ _

theorem row (n : xs.Nodup) (ind : Independent S xs) (a : V) (r : K) :
    tot xs (fun b => tot xs (fun c => wt (S.tri a b c r))) =
      (size (has S xs r a) xs:Int) := by
  rw [← weightSize]
  apply Fan.equalSum
  intro b _
  exact singleCount xs n (fun c => S.tri a b c r)
    (fun _ m _ v => uniqueThird S ind m v)

theorem rowCap (n : xs.Nodup) (ind : Independent S xs) (l : xs.length=18)
    {a : V} (ma : a ∈ xs) (r : K) : size (has S xs r a) xs ≤ 16 := by
  let R := fun b c => S.tri a b c r
  have irr (b : V) : ¬R b b := fun h => ((S.spec _ _ _ _).mp h).1.2.2 rfl
  have e := handshake R (fun _ _ h => swapEdge h) irr xs
  have q (ys : List V) : tot ys (fun b => tot xs (fun c => wt (R b c))) =
      (total (fun b => size (R b) xs) ys:Int) := by
    induction ys with
    | nil => rfl
    | cons b ys ih =>
      change tot xs (fun c => wt (R b c)) + tot ys (fun b => tot xs (fun c => wt (R b c))) = _
      rw [weightSize,ih,total,Int.natCast_add]
  have z := q xs
  unfold R at z e
  rw [row S n ind,e] at z
  have sub : xs.filter (testP (has S xs r a)) ⊆ xs.erase a := by
    intro b m
    simp only [List.mem_filter,testP,decide_eq_true_eq] at m
    obtain ⟨mb,c,_,t⟩ := m
    exact n.mem_erase_iff.mpr ⟨((S.spec _ _ _ _).mp t).1.1.symm,mb⟩
  have h := List.Nodup.length_le_of_subset (n.filter _) sub
  rw [List.length_erase_of_mem ma,l] at h
  change size (has S xs r a) xs ≤ 17 at h
  omega

def prune (xs : List V) : List V → List V
  | [] => xs
  | i::ys => prune (xs.erase i) ys

theorem drawStep (xs : List V) (k : Nat) (F : List V → Int) :
    tot (draws (k+1) xs) F =
      tot xs (fun i => tot (draws k (xs.erase i)) (fun ys => F (i::ys))) := by
  have aux (ts : List V) :
      tot (ts.flatMap (fun i => (draws k (xs.erase i)).map (i :: ·))) F =
        tot ts (fun i => tot (draws k (xs.erase i)) (fun ys => F (i::ys))) := by
    induction ts with
    | nil => rfl
    | cons i ts ih =>
      simp only [tot,List.flatMap_cons,List.map_append,List.map_map,List.sum_append,
        List.map_cons,List.sum_cons,Function.comp_def] at ih ⊢
      rw [ih]
  exact aux xs

theorem drawSplit (xs : List V) (k : Nat) (F : List V → Int) :
    tot (draws (k+1) xs) F =
      tot (draws k xs) (fun ys => tot (prune xs ys) (fun i => F (ys++[i]))) := by
  induction k generalizing xs F with
  | zero =>
    rw [drawStep]
    simp [draws,tot,prune]
  | succ k ih =>
    rw [drawStep,drawStep xs k]
    apply Fan.equalSum
    intro i _
    rw [ih]
    simp only [prune,List.cons_append]

theorem hitRow (ind : Independent S xs) (n : xs.Nodup) {a b c d : V}
    (t : S.tri a b c r) :
    hits S xs [a,b,c,d] ≤ wt (has S xs r a d)*120 := by
  by_cases z : has S xs r a d
  · rw [wt,if_pos z]
    exact hitCap S xs _ n ind
  rw [wt,if_neg z]
  let ts := (draws 5 xs).filter (testP (fun ys => Inc S ys [a,b,c,d]))
  have h : ts=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro ys v
    simp only [ts,List.mem_filter,testP,decide_eq_true_eq,drawMem _ _ _ n] at v
    obtain ⟨⟨_,_,u⟩,i,j,k,p,e,s,eq,g,w,y⟩ := v
    simp at eq
    obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
    have := ((S.spec _ _ _ _).mp t).2.symm.trans ((S.spec _ _ _ _).mp w).2
    subst s
    exact z ⟨e,u ((g e).mpr (by simp)),y⟩
  change (ts.length:Int) ≤ _
  simp [h]

def block (S : Config K) (xs ys : List V) :=
  tot (prune xs ys) (fun i => hits S xs (ys++[i]))

theorem blockBound (ind : Independent S xs) (n : xs.Nodup) {a b c : V}
    (m : [a,b,c] ⊆ xs) (t : S.tri a b c r) :
    block S xs [a,b,c] ≤ ((size (has S xs r a) xs:Int)-2)*120 := by
  let P := has S xs r a
  let F := fun i => wt (P i)
  obtain ⟨ab,ac,bc⟩ := ((S.spec _ _ _ _).mp t).1
  have ma := m (show a ∈ [a,b,c] by simp)
  have mb := m (show b ∈ [a,b,c] by simp)
  have mc := m (show c ∈ [a,b,c] by simp)
  have u := n.mem_erase_iff.mpr ⟨ab.symm,mb⟩
  have v := (n.erase a).mem_erase_iff.mpr ⟨bc.symm,n.mem_erase_iff.mpr ⟨ac.symm,mc⟩⟩
  have z : F a=0 := if_neg (by rintro ⟨i,_,h⟩; exact ((S.spec _ _ _ _).mp h).1.1 rfl)
  have y : F b=1 := if_pos ⟨c,mc,t⟩
  have x : F c=1 := if_pos ⟨b,mb,swapEdge t⟩
  have eq : (size (has S xs r a) xs:Int) = tot xs F := (weightSize _ _).symm
  rw [eraseTot _ F ma,eraseTot _ F u,eraseTot _ F v,z,y,x] at eq
  have w : (size (has S xs r a) xs:Int)-2 = tot (prune xs [a,b,c]) F := by
    simp only [prune]; omega
  rw [w,Int.mul_comm,← scale]
  apply mono
  intro d md
  rw [Int.mul_comm]
  exact hitRow S ind n t

theorem exactRow (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (l : xs.length=18) {a b c : V} (ma : a ∈ xs) (mb : b ∈ xs) (mc : c ∈ xs)
    (t : S.tri a b c r) : size (has S xs r a) xs = 16 := by
  have cap (ys : List V) (m : ys ∈ draws 3 xs) : block S xs ys ≤ 1680 := by
    obtain ⟨len,nd,sub⟩ := (drawMem _ _ _ n).mp m
    match ys with
    | [i,j,k] =>
      have g : Config.good i j k := by unfold Config.good; simp at nd; grind
      obtain ⟨u,h⟩ := S.existence i j k g
      have := blockBound S ind n sub h
      have := rowCap S n ind l (sub List.mem_cons_self) u
      omega
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at len
  have low := countLower S bad xs n ind
  rw [show 4=3+1 by rfl,drawSplit,l] at low
  change 1028160 * 8 ≤ tot (draws 3 xs) (block S xs) at low
  have sub : [a,b,c] ⊆ xs := by intro i m; simp at m; grind
  have nd : [a,b,c].Nodup := by
    have g := ((S.spec _ _ _ _).mp t).1
    unfold Config.good at g; simp; grind
  have m := (drawMem 3 xs _ n).mpr ⟨rfl,nd,sub⟩
  let ts := (draws 3 xs).erase [a,b,c]
  have z := mono ts (block S xs) (fun _ => 1680)
    (fun i h => cap i (List.mem_of_mem_erase h))
  rw [fixedTot] at z
  have len : ts.length=4895 := by unfold ts; rw [List.length_erase_of_mem m,drawLen,l]; decide
  rw [len] at z
  have pe := Config.permSum _ _ (block S xs) (List.perm_cons_erase m)
  change _ = block S xs [a,b,c] + tot ts (block S xs) at pe
  rw [pe] at low
  have := blockBound S ind n sub t
  have := rowCap S n ind l ma r
  omega

def sum3 (xs : List V) (F : V → V → V → Int) :=
  tot xs (fun a => tot xs (fun b => tot xs (F a b)))

theorem cycle3 (xs : List V) (F : V → V → V → Int) :
    sum3 xs F = sum3 xs (fun a b c => F b c a) := by
  unfold sum3
  rw [exchange xs xs (fun a b => tot xs (fun c => F b c a))]
  apply Fan.equalSum
  intro i _
  exact exchange xs xs (F i)

theorem add3 (xs : List V) (F G : V → V → V → Int) :
    sum3 xs (fun a b c => F a b c + G a b c) = sum3 xs F + sum3 xs G := by
  simp only [sum3,addTotals]

omit [IsCharP K 0] in
theorem tripleDiv (xs : List V) (r : K) :
    ∃ k : Int, sum3 xs (fun a b c => wt (S.tri a b c r)) = 3*k := by
  let F := fun a b c => wt (S.tri a b c r ∧ a<b ∧ a<c)
  let G := fun a b c => F b c a
  let H := fun a b c => G b c a
  have eq : (fun a b c => wt (S.tri a b c r)) =
      (fun a b c => F a b c + G a b c + H a b c) := by
    funext a b c
    have u : S.tri b c a r ↔ S.tri a b c r := ⟨fun h => S.rotate (S.rotate h),S.rotate⟩
    have v : S.tri c a b r ↔ S.tri a b c r := ⟨S.rotate,fun h => S.rotate (S.rotate h)⟩
    by_cases h : S.tri a b c r
    · skip
      have g : a≠b ∧ a≠c ∧ b≠c := ⟨fun e => h.2.2.2.1 (congrArg S.pt e),
        fun e => h.2.2.2.2.1 (congrArg S.pt e),fun e => h.2.2.2.2.2.1 (congrArg S.pt e)⟩
      simp only [H,G,F,wt,u,v,h,true_and,if_true]
      grind
    simp [F,G,H,wt,u,v,h]
  refine ⟨sum3 xs F,?_⟩
  have a : sum3 xs F=sum3 xs G := cycle3 xs F
  have b : sum3 xs G=sum3 xs H := cycle3 xs G
  rw [eq,add3,add3]
  omega

def used (S : Config K) (xs : List V) (r : K) (a : V) := ∃ b ∈ xs, has S xs r a b

theorem useCount (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (l : xs.length=18) (r : K) :
    ∃ k : Int, 16*(size (used S xs r) xs:Int)=3*k := by
  obtain ⟨k,e⟩ := tripleDiv S xs r
  refine ⟨k,?_⟩
  rw [← e,← weightSize,← scale]
  apply Fan.equalSum
  intro a ma
  rw [row S n ind]
  by_cases z : used S xs r a
  · rw [wt,if_pos z]
    obtain ⟨b,mb,c,mc,t⟩ := z
    rw [exactRow S bad n ind l ma mb mc t]; rfl
  · have no (b : V) (mb : b ∈ xs) : ¬has S xs r a b := fun h => z ⟨b,mb,h⟩
    have e : xs.filter (testP (has S xs r a))=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro b h
      simp only [List.mem_filter,testP,decide_eq_true_eq] at h
      exact no b h.1 h.2
    rw [wt,if_neg z]
    change 16*(0:Int) = ((xs.filter (testP (has S xs r a))).length:Int)
    simp [e]

def Occurs (S : Config K) (xs : List V) (r : K) := ∃ a ∈ xs, used S xs r a

theorem allUsed (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (l : xs.length=18) (h : Occurs S xs r) (i : V) (mi : i ∈ xs) : used S xs r i := by
  obtain ⟨a,ma,u⟩ := h
  have v := u
  obtain ⟨b,mb,c,mc,t⟩ := v
  have e := exactRow S bad n ind l ma mb mc t
  let ys := xs.filter (testP (has S xs r a))
  have miss : a ∉ ys := by
    intro m; simp only [ys,List.mem_filter,testP,decide_eq_true_eq] at m
    obtain ⟨_,j,_,z⟩ := m; exact ((S.spec _ _ _ _).mp z).1.1 rfl
  have ny : (a::ys).Nodup := List.nodup_cons.mpr ⟨miss,n.filter _⟩
  let zs := xs.filter (testP (used S xs r))
  have sub : (a::ys) ⊆ zs := by
    intro j m
    simp only [zs,List.mem_filter,testP,decide_eq_true_eq]
    rcases List.mem_cons.mp m with rfl|q
    · exact ⟨ma,u⟩
    simp only [ys,List.mem_filter,testP,decide_eq_true_eq] at q
    exact ⟨q.1,a,ma,hasSym S q.2⟩
  have low := ny.length_le_of_subset sub
  rw [List.length_cons] at low
  change ys.length=16 at e
  obtain ⟨k,hk⟩ := useCount S bad n ind l r
  change 16*(zs.length:Int)=3*k at hk
  apply Classical.byContradiction
  intro no
  have inc : zs ⊆ xs.erase i := by
    intro j m; simp only [zs,List.mem_filter,testP,decide_eq_true_eq] at m
    exact n.mem_erase_iff.mpr ⟨fun e => no (e ▸ m.2),m.1⟩
  have high := List.Nodup.length_le_of_subset (n.filter _) inc
  change zs.length ≤ _ at high
  rw [List.length_erase_of_mem mi] at high
  omega

theorem degree16 (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (l : xs.length=18) (h : Occurs S xs r) (i : V) (mi : i ∈ xs) :
    size (has S xs r i) xs=16 := by
  obtain ⟨b,mb,c,mc,t⟩ := allUsed S bad n ind l h i mi
  exact exactRow S bad n ind l mi mb mc t

def Missing (S : Config K) (xs : List V) (r : K) (i j : V) :=
  i≠j ∧ ¬has S xs r i j

theorem singleOfOne {α : Type} (xs : List α) (P : α → Prop)
    (e : tot xs (fun x => wt (P x))=1) :
    ∃ x ∈ xs, P x ∧ ∀ y ∈ xs, P y → y=x := by
  rw [tally] at e
  have l : (xs.filter (testP P)).length=1 := by omega
  obtain ⟨x,h⟩ := List.length_eq_one_iff.mp l
  have u (y : α) : y ∈ xs ∧ P y ↔ y=x := by
    have w : y ∈ xs.filter (testP P) ↔ y=x := by rw [h]; simp
    simpa only [List.mem_filter,testP,decide_eq_true_eq] using w
  have v := (u x).mpr rfl
  exact ⟨x,v.1,v.2,fun y m p => (u y).mp ⟨m,p⟩⟩

theorem missingOne (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (l : xs.length=18) (h : Occurs S xs r) (i : V) (mi : i ∈ xs) :
    ∃ j ∈ xs, Missing S xs r i j ∧ ∀ k ∈ xs, Missing S xs r i k → k=j := by
  apply singleOfOne
  have e : tot xs (fun j => wt (Missing S xs r i j) +
      (wt (has S xs r i j) + wt (j=i))) = tot xs (fun _ => 1) := by
    apply Fan.equalSum
    intro j _
    have no : ¬has S xs r i i := by
      rintro ⟨c,_,v⟩; exact ((S.spec _ _ _ _).mp v).1.1 rfl
    unfold wt Missing; grind
  have u := singleCount xs n (fun j => j=i) (by grind)
  have ex : ∃ j ∈ xs, j=i := ⟨i,mi,rfl⟩
  have a : tot xs (fun j => wt (j=i))=1 := u.trans (if_pos ex)
  rw [addTotals,addTotals,weightSize (has S xs r i),degree16 S bad n ind l h i mi,a,fixedTot,l] at e
  omega

def colors (S : Config K) (xs : List V) := S.palette.filter (testP (Occurs S xs))

theorem colorsMem (xs : List V) : r ∈ colors S xs ↔ Occurs S xs r := by
  simp only [colors,List.mem_filter,testP,decide_eq_true_eq]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨a,_,b,_,c,_,t⟩ := h
  rw [← ((S.spec _ _ _ _).mp t).2]
  exact (S.paletteSpec _ _ _).2

theorem colorsND (xs : List V) : (colors S xs).Nodup :=
  (S.paletteSpec 0 0 0).1.filter _

theorem pairColors (n : xs.Nodup) (ind : Independent S xs) (l : xs.length=18)
    {i j : V} (mi : i ∈ xs) (mj : j ∈ xs) (ij : i≠j) :
    tot (colors S xs) (fun r => wt (has S xs r i j))=16 := by
  let F := fun r k => wt (S.tri i j k r)
  have eq : tot (colors S xs) (fun r => wt (has S xs r i j)) =
      tot (colors S xs) (fun r => tot xs (F r)) := by
    apply Fan.equalSum
    intro r _
    exact (singleCount xs n (fun k => S.tri i j k r)
      (fun _ m _ v => uniqueThird S ind m v)).symm
  rw [eq,exchange]
  have e : tot xs (fun k => tot (colors S xs) (fun r => F r k)) =
      tot xs (fun k => wt (k≠i ∧ k≠j)) := by
    apply Fan.equalSum
    intro k mk
    unfold F
    rw [singleCount _ (colorsND S xs) _ (by
      intro r _ s _ a b
      exact ((S.spec _ _ _ _).mp a).2.symm.trans ((S.spec _ _ _ _).mp b).2)]
    apply congrArg wt; apply propext
    constructor
    · rintro ⟨r,_,t⟩
      have g := ((S.spec _ _ _ _).mp t).1
      exact ⟨g.2.1.symm,g.2.2.symm⟩
    rintro ⟨u,v⟩
    obtain ⟨r,t⟩ := S.existence i j k ⟨ij,u.symm,v.symm⟩
    exact ⟨r,(colorsMem S xs).mpr ⟨i,mi,j,mj,k,mk,t⟩,t⟩
  rw [e,eraseTot _ _ mi,eraseTot _ _ (n.mem_erase_iff.mpr ⟨ij.symm,mj⟩)]
  have w : tot ((xs.erase i).erase j) (fun k => wt (k≠i ∧ k≠j)) =
      tot ((xs.erase i).erase j) (fun _ => 1) := by
    apply Fan.equalSum
    intro k m
    obtain ⟨a,b⟩ := (n.erase i).mem_erase_iff.mp m
    exact if_pos ⟨(n.mem_erase_iff.mp b).1,a⟩
  rw [w,fixedTot,List.length_erase_of_mem (n.mem_erase_iff.mpr ⟨ij.symm,mj⟩),
    List.length_erase_of_mem mi,l]
  simp [wt]

theorem seventeen (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (l : xs.length=18) : (colors S xs).length=17 := by
  obtain ⟨i,mi⟩ := List.exists_mem_of_length_pos (show 0<xs.length by omega)
  let F := fun r j => wt (has S xs r i j)
  have w : tot (colors S xs) (fun r => tot xs (F r)) =
      tot (colors S xs) (fun _ => 16) := by
    apply Fan.equalSum
    intro r m
    unfold F
    rw [weightSize,degree16 S bad n ind l ((colorsMem S xs).mp m) i mi]
    rfl
  rw [fixedTot,exchange,eraseTot _ _ mi] at w
  have z : tot (colors S xs) (fun r => F r i) = tot (colors S xs) (fun _ => 0) := by
    apply Fan.equalSum
    intro r _
    exact if_neg (by rintro ⟨c,_,t⟩; exact ((S.spec _ _ _ _).mp t).1.1 rfl)
  have u : tot (xs.erase i) (fun j => tot (colors S xs) (fun r => F r j)) =
      tot (xs.erase i) (fun _ => 16) := by
    apply Fan.equalSum
    intro j m
    obtain ⟨ne,mj⟩ := n.mem_erase_iff.mp m
    exact pairColors S n ind l mi mj ne.symm
  rw [z,u,fixedTot,fixedTot,List.length_erase_of_mem mi,l] at w
  omega

theorem omittedColor (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (l : xs.length=18) {i j : V} (mi : i ∈ xs) (mj : j ∈ xs) (ij : i≠j) :
    ∃ r ∈ colors S xs, Missing S xs r i j ∧
      ∀ s ∈ colors S xs, Missing S xs s i j → s=r := by
  apply singleOfOne
  have e : tot (colors S xs) (fun r => wt (Missing S xs r i j)+wt (has S xs r i j)) =
      tot (colors S xs) (fun _ => 1) := by
    apply Fan.equalSum
    intro r _
    unfold wt Missing; grind
  rw [addTotals,pairColors S n ind l mi mj ij,fixedTot,seventeen S bad n ind l] at e
  omega

#print axioms missingOne
#print axioms seventeen
#print axioms omittedColor
end Leave
end
end Sites827.Rect
namespace Sites827.Rect
open Plane827 HullLoss827 Lean.Grind
noncomputable section
open Classical
set_option maxHeartbeats 1400000
variable {K : Type} [Field K] [IsCharP K 0]
namespace PartialMax
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

open IndependentStudy Apex Leave
variable (S : Config K) (f : Mask) {xs : List V} {r : K}
theorem corner (_sys : Independent S xs) {i j k : V} (a : Front S xs f i j) (b : Front S xs f j k)
    (no : ¬Good S xs r f j) : S.tri i j k r ∧ ¬Front S xs f k i := by
  have t : ∃ p, S.tri j k p r ∧ Front S xs f p j ∧ ¬Front S xs f k p := by
    exact Classical.byContradiction (fun h => no ⟨k,b,h⟩)
  obtain ⟨p,h,g,z⟩ := t
  have := uniqueIn S f a g
  subst p
  exact ⟨S.rotate (S.rotate h),z⟩

theorem step (sys : Independent S xs) {i j k l : V} (a : Front S xs f i j)
    (b : Front S xs f j k) (c : Front S xs f k l) :
    Good S xs r f j ∨ Good S xs r f k := by
  apply Classical.byContradiction; intro no
  obtain ⟨u,v⟩ := corner S f sys a b (fun t => no (.inl t))
  have w := (corner S f sys b c (fun t => no (.inr t))).1
  have e := uniqueThird S sys a.1 c.2.1 (S.rotate u) w
  subst l
  exact v c

theorem threeGood (sys : Independent S xs) (l : 3 ≤ xs.length) (n : xs.Nodup)
    {i j : V} (a : Front S xs f i j) : 3 ≤ size (Good S xs r f) xs := by
  obtain ⟨k,b,kj⟩ := before S f l n a
  obtain ⟨t,c,ti⟩ := before S f l n b
  have start : ∃ u v, Front S xs f u v ∧ Good S xs r f v := by
    rcases step S f sys c b a with h|h
    · exact ⟨t,k,c,h⟩
    · exact ⟨k,i,b,h⟩
  obtain ⟨p,q,pq,gq⟩ := start
  obtain ⟨s,sp,sq⟩ := before S f l n pq
  obtain ⟨u,us,up⟩ := before S f l n sp
  obtain ⟨v,vu,vs⟩ := before S f l n us
  obtain ⟨w,wv,wu⟩ := before S f l n vu
  have hit {x y : V} (mx : x ∈ xs) (my : y ∈ xs) (gx : Good S xs r f x)
      (gy : Good S xs r f y) (xy : x≠y) (xq : x≠q) (yq : y≠q) :
      3 ≤ size (Good S xs r f) xs := by
    have nd : [x,y,q].Nodup := by simp [xy,xq,yq]
    apply nd.length_le_of_subset
    intro z m
    apply List.mem_filter.mpr
    simp only [decide_eq_true_eq]
    have := pq.2.1
    simp at m; grind
  have sq' := sp.2.2.1
  have pq' := pq.2.2.1
  have us' := us.2.2.1
  have vu' := vu.2.2.1
  by_cases gp : Good S xs r f p
  · rcases step S f sys vu us sp with gu|gs
    · by_cases eq : u=q
      · subst u
        have gs : Good S xs r f s := by
          apply Classical.byContradiction; intro no
          exact (corner S f sys us sp no).2 pq
        exact hit sp.1 pq.1 gs gp sq' sq pq'
      exact hit us.1 pq.1 gu gp up eq pq'
    exact hit sp.1 pq.1 gs gp sq' sq pq'
  have gs := (step S f sys us sp pq).resolve_right gp
  have uq : u≠q := by
    rintro rfl
    exact (corner S f sys sp pq gp).2 us
  rcases step S f sys wv vu us with gv|gu
  · by_cases e : v=q
    · subst v
      have z := (corner S f sys sp pq gp).1
      by_cases gu : Good S xs r f u
      · exact hit us.1 sp.1 gu gs us' uq sq
      have z' := (corner S f sys vu us gu).1
      have eq := uniqueThird S sys pq.1 us.1 (swapEdge z) (S.rotate (S.rotate z'))
      exact False.elim (up eq.symm)
    exact hit vu.1 sp.1 gv gs vs e sq
  exact hit us.1 sp.1 gu gs us' uq sq

theorem sideSign (sys : Independent S xs) (mx : Maximal S xs r)
    {i j k x : V} {o : Pt K} (mi : i ∈ xs) (mj : j ∈ xs) (mk : k ∈ xs)
    (t : S.tri i j k r) (u : d (S.pt i) o=r) (w : d (S.pt j) o=r)
    (m : x ∈ xs) (xi : x≠i) (xj : x≠j) (xk : x≠k) :
    (negB (area (S.pt i) (S.pt j) (S.pt x)) ^^ negB (area (S.pt i) (S.pt j) o)) =
      decide (0 < d (S.pt x) o-r) := by
  have ij := ((S.spec _ _ _ _).mp t).1.1
  obtain ⟨s,h⟩ := S.existence i j x ⟨ij,xi.symm,xj.symm⟩
  have lt : s<r := by
    have := mx i mi j mj x m s h
    have ne : s ≠ r := by
      rintro rfl
      exact xk (uniqueThird S sys m mk h t)
    grind
  obtain ⟨v,hv⟩ := h.2.2.2.2.2.2
  have pos := distPositive _ _ (fun e => ij (S.inj e))
  apply powerSign u w hv lt pos
  have := S.general i j x ij xi.symm xj.symm
  unfold noncol at this; unfold area; grind

theorem lost (sys : Independent S xs) (mx : Maximal S xs r)
    (n : xs.Nodup) (l : 4 ≤ xs.length) {i j : V} (mi : i ∈ xs) (mj : j ∈ xs) (_ij : i≠j) (present : has S xs r i j) :
    ∃ a b : Bool, ∀ g : Mask, g i=a → g j=b → Front S xs g i j → ¬Good S xs r g i := by
  obtain ⟨k,mk,t⟩ := present
  obtain ⟨o,u,v,w⟩ := t.2.2.2.2.2.2
  obtain ⟨ij,ik,jk⟩ := ((S.spec _ _ _ _).mp t).1
  obtain ⟨a,b,H⟩ := bits (negB (area (S.pt i) (S.pt j) (S.pt k)))
    (negB (area (S.pt i) (S.pt j) o)) (negB (area (S.pt k) (S.pt i) o))
    (negB (area (S.pt j) (S.pt k) o))
  refine ⟨a,b,?_⟩
  intro g gi gj h good
  subst a b
  have pos := h.2.2.2 k mk ik.symm jk.symm
  have e : negB (D S g i j k)=false := by unfold negB; simp; grind
  rw [negD _ _ _ _ _ ij ik jk] at e
  have sign (x : V) (m : x ∈ xs) (xi : x≠i) (xj : x≠j) (xk : x≠k) :
      0<D S g k i x ∧ D S g j k x < 0 := by
    have p := h.2.2.2 x m xi xj
    have q : negB (D S g i j x)=false := by unfold negB; simp; grind
    rw [negD _ _ _ _ _ ij xi.symm xj.symm] at q
    have z := H _ _ _ _ _ _ e (sideSign S sys mx mi mj mk t u v m xi xj xk)
      (sideSign S sys mx mk mi mj (S.rotate (S.rotate t)) w u m xk xi xj)
      (sideSign S sys mx mj mk mi (S.rotate t) v w m xj xk xi) q
    rw [← negD S g k i x ik.symm xk.symm xi.symm,← negD S g j k x jk xj.symm xk.symm] at z
    have := dn S g ik.symm xk.symm xi.symm
    unfold negB at z; simp at z; grind
  have ki : Front S xs g k i := by
    refine ⟨mk,mi,ik.symm,?_⟩
    intro x m xk xi
    by_cases q : x=j
    · subst x; rw [cyc]; exact pos
    exact (sign x m xi q xk).1
  have no : ¬Front S xs g j k := by
    intro z
    have sub : xs ⊆ [i,j,k] := by
      intro x m
      apply Classical.byContradiction
      intro q
      simp at q
      have := (sign x m q.1 q.2.1 q.2.2).2
      have := z.2.2.2 x m q.2.1 q.2.2
      grind
    have := n.length_le_of_subset sub
    simp at this; omega
  obtain ⟨j',h',no'⟩ := good
  have := uniqueOut S g h h'
  subst j'
  exact no' ⟨k,t,ki,no⟩

theorem prizeCap (sys : Independent S xs) (mx : Maximal S xs r)
    (n : xs.Nodup) (l : 4 ≤ xs.length) {i j : V} (mi : i ∈ xs) (mj : j ∈ xs) (ij : i≠j) :
    tot (masks xs) (fun g => wt (prize S xs r i j g)) ≤ 3 + wt (Missing S xs r i j) := by
  let ys := (masks xs).filter (testP (prize S xs r i j))
  let code := fun g : Mask => (g i,g j)
  have info (g : Mask) (m : g ∈ ys) : (∀ x, x ∉ xs → g x=false) ∧
      Front S xs g i j ∧ Good S xs r g i := by
    simpa only [ys,List.mem_filter,testP,decide_eq_true_eq,maskMem] using! m
  have nd : ys.Nodup := (maskND xs n).filter _
  have un : (ys.map code).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ nd
    intro g h mg mh ne e
    have ⟨gi,gj⟩ := Prod.mk.inj e
    apply ne
    funext x
    obtain ⟨og,u,_⟩ := info g mg
    obtain ⟨oh,v,_⟩ := info h mh
    by_cases m : x ∈ xs
    · by_cases s : x=i ∨ x=j
      · grind
      have xi : x≠i := by grind
      have xj : x≠j := by grind
      have p := u.2.2.2 x m xi xj
      have q := v.2.2.2 x m xi xj
      unfold D at p q
      rw [gi,gj] at p
      unfold sg at p q
      grind
    exact (og x m).trans (oh x m).symm
  rw [tally]
  change (ys.length:Int) ≤ _
  by_cases t : has S xs r i j
  · obtain ⟨a,b,no⟩ := lost S sys mx n l mi mj ij t
    have sub : ys.map code ⊆ [(!a,b),(a,!b),(!a,!b)] := by
      intro c m
      obtain ⟨g,mg,rfl⟩ := List.mem_map.mp m
      have z := info g mg
      have q : ¬(g i=a ∧ g j=b) := fun h => no g h.1 h.2 z.2.1 z.2.2
      simp [code]; cases a <;> cases b <;> cases u : g i <;> cases v : g j <;> simp_all only [Bool.not_true,Bool.not_false] <;> grind
    have bound := un.length_le_of_subset sub
    rw [List.length_map] at bound
    change ys.length ≤ 3 at bound
    simp [wt,Missing,t]; omega
  · have sub : ys.map code ⊆ [(false,false),(false,true),(true,false),(true,true)] := by
      intro c _
      obtain ⟨a,b⟩ := c
      cases a <;> cases b <;> simp
    have bound := un.length_le_of_subset sub
    rw [List.length_map] at bound
    change ys.length ≤ 4 at bound
    simp [wt,Missing,t,ij]; omega
theorem rowBound (sys : Independent S xs) (mx : Maximal S xs r)
    (n : xs.Nodup) (l : 4 ≤ xs.length) (i : V) (mi : i ∈ xs) :
    tot (masks xs) (fun g => wt (Good S xs r g i)) ≤ ((xs.length:Int)-1)*3 + (size (Missing S xs r i) xs:Int) := by
  let F := fun g j => wt (prize S xs r i j g)
  have a : tot (masks xs) (fun g => wt (Good S xs r g i)) ≤
      tot (masks xs) (fun g => tot (xs.erase i) (F g)) := by
    apply mono
    intro g _
    unfold F
    rw [tally]
    unfold wt
    split
    next t =>
      obtain ⟨j,h,_⟩ := t
      have m : j ∈ (xs.erase i).filter (testP (prize S xs r i · g)) := by
        simp only [List.mem_filter,testP,decide_eq_true_eq]
        exact ⟨n.mem_erase_iff.mpr ⟨h.2.2.1.symm,h.2.1⟩,h,by exact ⟨j,h,by assumption⟩⟩
      exact Int.ofNat_le.mpr (List.length_pos_of_mem m)
    omega
  rw [exchange] at a
  have u := mono (xs.erase i) (fun j => tot (masks xs) (fun g => F g j))
    (fun j => 3 + wt (Missing S xs r i j))
    (fun j m => prizeCap S sys mx n l mi (n.mem_erase_iff.mp m).2 (n.mem_erase_iff.mp m).1.symm)
  rw [addTotals,fixedTot,List.length_erase_of_mem mi] at u
  rw [← weightSize,eraseTot _ _ mi]
  have z : wt (Missing S xs r i i) = 0 := if_neg (fun h => h.1 rfl)
  rw [z]
  omega

def score (S : Config K) (xs : List V) (r : K) (g : Mask) :=
  size (Good S xs r g) xs

def slack (S : Config K) (xs : List V) (r : K) :=
  tot (masks xs) (fun g => (score S xs r g:Int) - 3 * wt (Live S xs g))

def misses (S : Config K) (xs : List V) (r : K) :=
  tot xs (fun i => (size (Missing S xs r i) xs:Int))

theorem scoreBound (sys : Independent S xs) (mx : Maximal S xs r)
    (n : xs.Nodup) (l : 4 ≤ xs.length) :
    tot (masks xs) (fun g => (score S xs r g:Int)) ≤
      (xs.length:Int)*(((xs.length:Int)-1)*3) + misses S xs r := by
  let W := fun g i => wt (Good S xs r g i)
  have e : tot (masks xs) (fun g => (score S xs r g:Int)) =
      tot (masks xs) (fun g => tot xs (W g)) := by
    apply Fan.equalSum
    intro g _
    exact (weightSize _ _).symm
  rw [e,exchange]
  have z := mono xs (fun i => tot (masks xs) (fun g => W g i))
    (fun i => ((xs.length:Int)-1)*3 + (size (Missing S xs r i) xs:Int)) (rowBound S sys mx n l)
  rw [addTotals,fixedTot] at z
  exact z

theorem spare (sys : Independent S xs) (mx : Maximal S xs r)
    (n : xs.Nodup) (l : 4 ≤ xs.length) :
    0 ≤ slack S xs r ∧ slack S xs r + 6 ≤ misses S xs r := by
  have b := scoreBound S sys mx n l
  have low := lower S xs n (by omega)
  let F := fun g => (score S xs r g:Int)
  let G := fun g => 3*wt (Live S xs g)
  have e : tot (masks xs) F = slack S xs r + 3*count S xs := by
    unfold count slack
    rw [← scale,← addTotals]
    apply Fan.equalSum
    intro g _
    unfold F; omega
  have z : tot (masks xs) G ≤ tot (masks xs) F := by
    apply mono
    intro g _
    unfold F G score wt
    split
    next t =>
      obtain ⟨i,j,h⟩ := t
      have := threeGood (r:=r) S g sys (by omega) n h
      omega
    omega
  have u : tot (masks xs) G = 3*count S xs := scale _ _ _
  rw [← Int.mul_assoc] at b
  change tot (masks xs) F ≤ _ at b
  omega

theorem tightMasks (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (l : xs.length=18) (h : Occurs S xs r) (mx : Maximal S xs r) :
    misses S xs r = 18 ∧ slack S xs r ≤ 12 ∧
    296 ≤ num (masks xs) (fun g => Live S xs g ∧ score S xs r g=3) := by
  have eq : misses S xs r = tot xs (fun _ => 1) := by
    apply Fan.equalSum
    intro i mi
    obtain ⟨j,mj,p,u⟩ := missingOne S bad n ind l h i mi
    rw [← weightSize,singleCount xs n (Missing S xs r i) (fun x a y b c d =>
      (u x a c).trans (u y b d).symm)]
    exact if_pos ⟨j,mj,p⟩
  rw [fixedTot,l] at eq
  have z := spare S ind mx n (by omega)
  have low := lower S xs n (by omega)
  rw [l] at low
  have up : count S xs ≤ slack S xs r + num (masks xs) (fun g => Live S xs g ∧ score S xs r g=3) := by
    unfold count slack
    rw [numTot,← addTotals]
    apply mono
    intro g _
    by_cases v : Live S xs g
    · have a := v
      obtain ⟨i,j,t⟩ := a
      have b : 3 ≤ score S xs r g := threeGood S g ind (by omega) n t
      simp only [wt,v,if_true,true_and]
      split <;> omega
    simp [wt,v]
  omega

#print axioms spare
#print axioms tightMasks
end PartialMax
end
end Sites827.Rect
namespace Sites827.Rect
open Plane827 HullLoss827 Lean.Grind
noncomputable section
open Classical
set_option maxHeartbeats 1400000
variable {K : Type} [Field K] [IsCharP K 0]
namespace Rigid
open IndependentStudy Apex Leave
variable (S : Config K) {xs : List V} {r : K}

def ways (S : Config K) (xs ys : List V) := num (draws 4 xs) (Inc S ys)

theorem ways8 (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (l : xs.length=18) {ys : List V} (m : ys ∈ draws 5 xs) : ways S xs ys=8 := by
  have cap (ys : List V) (m : ys ∈ draws 3 xs) : block S xs ys ≤ 1680 := by
    obtain ⟨len,nd,sub⟩ := (drawMem _ _ _ n).mp m
    match ys with
    | [i,j,k] =>
      have g : Config.good i j k := by unfold Config.good; simp at nd; grind
      obtain ⟨u,h⟩ := S.existence i j k g
      have := blockBound S ind n sub h
      have := rowCap S n ind l (sub List.mem_cons_self) u
      omega
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at len
  have upper := mono (draws 3 xs) (block S xs) (fun _ => 1680) cap
  rw [fixedTot,drawLen,l] at upper
  have eq : tot (draws 3 xs) (block S xs) = tot (draws 5 xs) (ways S xs) := by
    rw [show tot (draws 3 xs) (block S xs)=tot (draws 4 xs) (hits S xs) from
      (drawSplit xs 3 (hits S xs)).symm]
    unfold hits ways
    simp only [numTot]
    exact exchange _ _ (fun zs ys => if Inc S ys zs then 1 else 0)
  rw [eq] at upper
  have low (us : List V) (v : us ∈ draws 5 xs) : 8 ≤ ways S xs us := by
    obtain ⟨k,d,sub⟩ := (drawMem _ _ _ n).mp v
    obtain ⟨a,b,c,i,j,r,u⟩ := onlyVertex S bad ind sub d k
    exact Int.ofNat_le.mpr ((eightND u.1).length_le_of_subset (eightInc S n sub u))
  have a := low ys m
  let ts := (draws 5 xs).erase ys
  have b := mono ts (fun _ => 8) (ways S xs) (fun u v => low u (List.mem_of_mem_erase v))
  have len : ts.length=1028159 := by unfold ts; rw [List.length_erase_of_mem m,drawLen,l]; decide
  rw [fixedTot,len] at b
  have pe := Config.permSum _ _ (ways S xs) (List.perm_cons_erase m)
  change _ = ways S xs ys + tot ts (ways S xs) at pe
  rw [pe] at upper
  change _ ≤ 4896*1680 at upper
  omega

theorem uniqueCollision (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (l : xs.length=18) {ys : List V} (sub : ys ⊆ xs) (d : ys.Nodup) (k : ys.length=5)
    {a b c i j a' b' c' i' j' : V} {s : K}
    (h : S.free ys a b c i j r) (g : S.free ys a' b' c' i' j' s) :
    a=a' ∧ r=s ∧ [a',b',c',i'] ∈ eight a b c i j := by
  let ts := (draws 4 xs).filter (testP (Inc S ys))
  have len := ways8 S bad n ind l ((drawMem _ _ _ n).mpr ⟨k,d,sub⟩)
  change (ts.length:Int)=8 at len
  have m : [a',b',c',i'] ∈ ts := eightInc S n sub g List.mem_cons_self
  have u : [a',b',c',i'] ∈ eight a b c i j := by
    apply Classical.byContradiction
    intro no
    have nd := List.nodup_cons.mpr ⟨no,eightND h.1⟩
    have inc : ([a',b',c',i']::eight a b c i j) ⊆ ts := by
      intro t q
      rcases List.mem_cons.mp q with rfl|e
      · exact m
      exact eightInc S n sub h e
    have z := nd.length_le_of_subset inc
    change 9 ≤ ts.length at z
    omega
  refine ⟨?_,?_,u⟩
  · simp [eight] at u; grind
  have x := h.2.2.1
  have y := h.2.2.2.1
  have p := g.2.2.1
  have eq (z w : V) (t : S.tri a z w r) (v : S.tri a z w s) : r=s :=
    ((S.spec _ _ _ _).mp t).2.symm.trans ((S.spec _ _ _ _).mp v).2
  simp only [eight,List.mem_cons,List.not_mem_nil,or_false] at u
  rcases u with e|e|e|e|e|e|e|e <;> simp at e <;> obtain ⟨rfl,rfl,rfl,rfl⟩ := e
  · exact eq _ _ x p
  · exact eq _ _ x p
  · exact eq _ _ (swapEdge x) p
  · exact eq _ _ (swapEdge x) p
  · exact eq _ _ y p
  · exact eq _ _ y p
  · exact eq _ _ (swapEdge y) p
  · exact eq _ _ (swapEdge y) p

theorem counts18 (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (l : xs.length=18) (h : Occurs S xs r) :
    sum3 xs (fun a b c => wt (S.tri a b c r)) = 6*48 ∧
    sides (Missing S xs r) xs = 9 := by
  constructor
  · have eq : sum3 xs (fun a b c => wt (S.tri a b c r)) = tot xs (fun _ => 16) := by
      apply Fan.equalSum
      intro i mi
      rw [row S n ind,degree16 S bad n ind l h i mi]
      rfl
    rw [eq,fixedTot,l]; rfl
  · have one (i : V) (m : i ∈ xs) : size (Missing S xs r i) xs=1 := by
      obtain ⟨j,mj,p,u⟩ := missingOne S bad n ind l h i m
      have z := singleCount xs n (Missing S xs r i) (fun x a y b c d =>
        (u x a c).trans (u y b d).symm)
      rw [weightSize,show wt (∃ x ∈ xs, Missing S xs r i x)=1 from if_pos ⟨j,mj,p⟩] at z
      omega
    have length (ys : List V) (sub : ys ⊆ xs) :
        total (fun i => size (Missing S xs r i) xs) ys=ys.length := by
      induction ys with
      | nil => rfl
      | cons a ys ih =>
        rw [total,one a (sub List.mem_cons_self),ih (fun _ m => sub (List.mem_cons_of_mem _ m)),
          List.length_cons,Nat.add_comm]
    have z := handshake (Missing S xs r)
      (fun i j x => ⟨x.1.symm,fun y => x.2 (hasSym S y)⟩) (fun i x => x.1 rfl) xs
    rw [length xs (fun _ m => m),l] at z
    omega

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem maximum18 (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (l : xs.length=18) :
    ∃ r ∈ colors S xs, Maximal S xs r ∧
      0 ≤ PartialMax.slack S xs r ∧ PartialMax.slack S xs r ≤ 12 ∧
      296 ≤ num (masks xs) (fun g => Live S xs g ∧ PartialMax.score S xs r g=3) ∧
      924 ≤ tot (masks xs) (fun g => (PartialMax.score S xs r g:Int)) ∧
      tot (masks xs) (fun g => (PartialMax.score S xs r g:Int)) ≤ 936 := by
  have len := seventeen S bad n ind l
  obtain ⟨r,m,t⟩ := maxIn (colors S xs) (by intro e; simp [e] at len)
  have mx : Maximal S xs r := fun a ma b mb c mc s u =>
    t _ ((colorsMem S xs).mpr ⟨a,ma,b,mb,c,mc,u⟩)
  obtain ⟨miss,up,v⟩ := PartialMax.tightMasks S bad n ind l ((colorsMem S xs).mp m) mx
  have z := (PartialMax.spare S ind mx n (by omega)).1
  refine ⟨r,m,mx,z,up,v,?_,?_⟩
  · have e : tot (masks xs) (fun g => (PartialMax.score S xs r g:Int)) =
        PartialMax.slack S xs r + 3*count S xs := by
      unfold count PartialMax.slack
      rw [← scale,← addTotals]
      apply Fan.equalSum
      intro g _
      omega
    have lo := lower S xs n (by omega)
    rw [l] at lo
    omega
  · have := PartialMax.scoreBound S ind mx n (by omega)
    rw [l,miss] at this
    exact this

#print axioms uniqueCollision
#print axioms counts18
#print axioms maximum18
end Rigid
end
end Sites827.Rect
namespace Sites827.Rect
open Plane827 HullLoss827 Lean.Grind
noncomputable section
open Classical
set_option maxHeartbeats 1400000
variable {K : Type} [Field K] [IsCharP K 0]
namespace Extension
open Rigid IndependentStudy Apex Leave
variable (S : Config K) {xs : List V} {r : K}
variable {U : List V} {a b c d x : V}

def face (S : Config K) (U : List V) (d : V) :=
  match U.erase d with
  | [i,j,k] => S.rad i j k
  | _ => 0

def Outer (S : Config K) (U : List V) (x : V) :=
  ∃ a b c d r, S.free (x::U) x a b c d r

def Internal (S : Config K) (U : List V) (d x : V) :=
  ∃ a ∈ U, S.tri a d x (face S U d)

def blocked (S : Config K) (xs U : List V) (d : V) :=
  ∃ a ∈ U, Missing S xs (face S U d) d a

def outside (xs U : List V) := xs.filter (testP (fun x => x ∉ U))

theorem outMem : x ∈ outside xs U ↔ x ∈ xs ∧ x ∉ U := by simp [outside,testP]

theorem outLen (n : xs.Nodup) (u : U.Nodup) (s : U ⊆ xs) :
    (outside xs U).length + U.length = xs.length := by
  let ys := xs.filter (testP (fun x => x ∈ U))
  have p := List.perm_ext_iff_of_nodup (show ys.Nodup from n.filter _) u
  have eq : ys.Perm U := by
    apply p.mpr
    intro i; simp [ys,testP]; exact fun h => s h
  have z := sizes (fun x => x ∈ U) xs
  change ys.length + (outside xs U).length = xs.length at z
  rw [eq.length_eq] at z; omega

theorem faceData (u : U.Nodup) (l : U.length=4) (m : d ∈ U) :
    ∃ i j k, [i,j,k,d].Nodup ∧ (∀ t, t ∈ U ↔ t ∈ [i,j,k,d]) ∧ S.tri i j k (face S U d) := by
  have len := List.length_erase_of_mem m
  have mem (i : V) : i ∈ U.erase d ↔ i≠d ∧ i ∈ U := u.mem_erase_iff
  have nd := u.erase d
  unfold face
  generalize U.erase d = vs at *
  match vs with
  | [i,j,k] =>
    refine ⟨i,j,k,?_,?_,?_⟩
    · have := mem d; simp at this nd ⊢; grind
    · intro t; have := mem t; simp at this ⊢; grind
    · exact (S.spec _ _ _ _).mpr ⟨by unfold Config.good; simp at nd; grind,rfl⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp [l] at len

theorem rootFace (u : U.Nodup) (l : U.length=4) (m : d ∈ U) (v : a ∈ U) (ne : a≠d) :
    ∃ b c, [a,b,c,d].Nodup ∧ (∀ t, t ∈ U ↔ t ∈ [a,b,c,d]) ∧ S.tri a b c (face S U d) := by
  obtain ⟨i,j,k,nd,eq,h⟩ := faceData S u l m
  have z := (eq a).mp v
  obtain ⟨b,c,t,w⟩ := S.reroot h (t:=a) (by simp at z ⊢; grind)
  refine ⟨b,c,?_,?_,t⟩
  · have g := ((S.spec _ _ _ _).mp t).1
    have := w d; unfold Config.good at g; simp at nd this ⊢; grind
  intro y; rw [eq]; have := w y; simp at this ⊢; grind

theorem faceEq (u : U.Nodup) (l : U.length=4) (nd : [a,b,c,d].Nodup)
    (eq : ∀ t, t ∈ U ↔ t ∈ [a,b,c,d]) (h : S.tri a b c r) : face S U d=r := by
  obtain ⟨i,j,n,v,w⟩ := rootFace S u l ((eq d).mpr (by simp)) ((eq a).mpr (by simp))
    (show a≠d by simp at nd; grind)
  have f : S.tri a b c (face S U d) := by
    have p := (v b).mp ((eq b).mpr (by simp))
    have q := (v c).mp ((eq c).mpr (by simp))
    simp at p q n nd
    have g := swapEdge w
    change S.tri a j i (face S U d) at g
    grind
  exact ((S.spec _ _ _ _).mp f).2.symm.trans ((S.spec _ _ _ _).mp h).2

theorem internalFree (ind : Independent S xs) (u : U.Nodup) (l : U.length=4)
    (s : U ⊆ xs) (m : d ∈ U) (v : x ∈ outside xs U) (p : Internal S U d x) :
    ∃ a b c, S.free (x::U) a b c d x (face S U d) := by
  obtain ⟨a,ma,t⟩ := p
  have ad := ((S.spec _ _ _ _).mp t).1.1
  obtain ⟨b,c,nd,eq,h⟩ := rootFace S u l m ma ad
  obtain ⟨mx,no⟩ := outMem.mp v
  have sub : x::U ⊆ xs := by intro i z; rcases List.mem_cons.mp z with rfl|e; exact mx; exact s e
  have clean : ¬S.bad (x::U) := by
    rintro ⟨i,j,k,p,r,w,q,ne,f,g⟩
    exact ne (uniqueThird S ind (sub w.2.2) (sub q) f g)
  refine ⟨a,b,c,S.clean (by simp [l]) clean h t ?_ ?_⟩
  · intro y z; simp only [List.mem_cons,eq]; simp at z ⊢; grind
  have := eq x; unfold Config.different; simp at nd this ⊢; grind

omit [IsCharP K 0] in
theorem turnFree {ys : List V} (h : S.free ys a b c d x r) : S.free ys a b c x d r := by
  obtain ⟨n,m,u,v,z⟩ := h
  refine ⟨?_,?_,u,swapEdge v,?_⟩
  · simp at n ⊢; grind
  · intro i; rw [m]; simp; grind
  · intro i j mi mj; exact z _ _ mi (by simp at mj ⊢; grind)

theorem internalOfFree (u : U.Nodup) (l : U.length=4) (no : x ∉ U)
    (h : S.free (x::U) a b c d x r) : d ∈ U ∧ Internal S U d x := by
  have nd := h.1
  have e (i : V) : i ∈ U ↔ i ∈ [a,b,c,d] := by
    have := h.2.1 i; simp at this nd ⊢; grind
  have v := faceEq S u l (show [a,b,c,d].Nodup by simp at nd ⊢; grind) e h.2.2.1
  exact ⟨(e d).mpr (by simp),a,(e a).mpr (by simp),v.symm ▸ h.2.2.2.1⟩

theorem classify (bad : S.Counter) (ind : Independent S xs) (u : U.Nodup) (l : U.length=4)
    (s : U ⊆ xs) (v : x ∈ outside xs U) :
    Outer S U x ∨ ∃ d ∈ U, Internal S U d x := by
  obtain ⟨mx,no⟩ := outMem.mp v
  have sub : x::U ⊆ xs := by intro i z; rcases List.mem_cons.mp z with rfl|e; exact mx; exact s e
  obtain ⟨a,b,c,d,e,r,h⟩ := onlyVertex S bad ind sub (List.nodup_cons.mpr ⟨no,u⟩) (by simp [l])
  have := (h.2.1 x).mp List.mem_cons_self
  simp at this
  rcases this with rfl|rfl|rfl|rfl|rfl
  · exact .inl ⟨_,_,_,_,_,h⟩
  · exact .inr ⟨_,internalOfFree S u l no (turnFree S (S.reverse h))⟩
  · exact .inr ⟨_,internalOfFree S u l no (S.reverse h)⟩
  · exact .inr ⟨_,internalOfFree S u l no (turnFree S h)⟩
  · exact .inr ⟨_,internalOfFree S u l no h⟩

theorem column (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (len : xs.length=18) (u : U.Nodup) (l : U.length=4) (s : U ⊆ xs)
    (v : x ∈ outside xs U) :
    wt (Outer S U x) + tot U (fun d => wt (Internal S U d x)) = 1 := by
  obtain ⟨mx,no⟩ := outMem.mp v
  have sub : x::U ⊆ xs := by intro i z; rcases List.mem_cons.mp z with rfl|e; exact mx; exact s e
  have one (i : V) (mi : i ∈ U) (j : V) (mj : j ∈ U) (p : Internal S U i x) (q : Internal S U j x) :
      i=j := by
    obtain ⟨a,b,c,h⟩ := internalFree S ind u l s mi v p
    obtain ⟨a',b',c',g⟩ := internalFree S ind u l s mj v q
    obtain ⟨rfl,e,_⟩ := uniqueCollision S bad n ind len sub (List.nodup_cons.mpr ⟨no,u⟩) (by simp [l]) h g
    have t := h.2.2.2.1
    rw [e] at t
    exact uniqueThird S ind (s mi) (s mj) (swapEdge t) (swapEdge g.2.2.2.1)
  have excl : Outer S U x → ¬∃ d ∈ U, Internal S U d x := by
    rintro ⟨a,b,c,d,r,h⟩ ⟨i,mi,t⟩
    obtain ⟨a',b',c',g⟩ := internalFree S ind u l s mi v t
    have e := (uniqueCollision S bad n ind len sub (List.nodup_cons.mpr ⟨no,u⟩) (by simp [l]) h g).1
    have w := g.1; simp at w; grind
  rw [singleCount _ u _ one]
  have := classify S bad ind u l s v
  unfold wt; grind

theorem outsideThird (ind : Independent S xs) (u : U.Nodup) (l : U.length=4) (s : U ⊆ xs)
    (m : d ∈ U) (v : a ∈ U) (t : S.tri a d x (face S U d)) : x ∉ U := by
  intro p
  obtain ⟨ad,ax,dx⟩ := ((S.spec _ _ _ _).mp t).1
  obtain ⟨b,c,nd,eq,h⟩ := rootFace S u l m v ad
  have q := (eq x).mp p
  have mb := s ((eq b).mpr (by simp))
  have mc := s ((eq c).mpr (by simp))
  simp at q nd
  have z : x=b ∨ x=c := by grind
  rcases z with rfl|rfl
  · have := uniqueThird S ind (s m) mc (swapEdge t) h; grind
  · have := uniqueThird S ind (s m) mb (swapEdge t) (swapEdge h); grind

theorem rowCount (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (len : xs.length=18) (u : U.Nodup) (l : U.length=4) (s : U ⊆ xs)
    (m : d ∈ U) :
    tot (outside xs U) (fun x => wt (Internal S U d x)) + wt (blocked S xs U d) = 3 := by
  let r := face S U d
  let F := fun x a => wt (S.tri a d x r)
  have byX : tot (outside xs U) (fun x => wt (Internal S U d x)) =
      tot (outside xs U) (fun x => tot U (F x)) := by
    apply Fan.equalSum
    intro x _
    exact (singleCount U u (fun a => S.tri a d x r) (fun i mi j mj p q =>
      uniqueThird S ind (s mi) (s mj) (S.rotate p) (S.rotate q))).symm
  have byA : tot U (fun a => tot (outside xs U) (fun x => F x a)) =
      tot U (fun a => wt (has S xs r d a)) := by
    apply Fan.equalSum
    intro a ma
    unfold F
    rw [singleCount _ (show (outside xs U).Nodup from n.filter _) _
      (fun i mi j mj => uniqueThird S ind (outMem.mp mi).1 (outMem.mp mj).1)]
    apply congrArg wt; apply propext
    constructor
    · rintro ⟨x,mx,t⟩; exact hasSym S ⟨x,(outMem.mp mx).1,t⟩
    intro h
    obtain ⟨x,mx,t⟩ := hasSym S h
    exact ⟨x,outMem.mpr ⟨mx,outsideThird S ind u l s m ma t⟩,t⟩
  have oc : Occurs S xs r := by
    obtain ⟨i,j,k,_,e,h⟩ := faceData S u l m
    exact ⟨i,s ((e i).mpr (by simp)),j,s ((e j).mpr (by simp)),k,s ((e k).mpr (by simp)),h⟩
  obtain ⟨w,_,_,one⟩ := missingOne S bad n ind len oc d (s m)
  have miss : tot U (fun a => wt (Missing S xs r d a)) = wt (blocked S xs U d) :=
    singleCount U u _ (fun i mi j mj p q => (one i (s mi) p).trans (one j (s mj) q).symm)
  have diag : tot U (fun a => wt (a=d))=1 :=
    (singleCount U u _ (by grind)).trans (if_pos ⟨d,m,rfl⟩)
  have count : tot U (fun a => wt (has S xs r d a)+wt (Missing S xs r d a)+wt (a=d)) =
      tot U (fun _ => 1) := by
    apply Fan.equalSum
    intro a _
    have no : ¬has S xs r d d := by
      rintro ⟨x,_,t⟩; exact ((S.spec _ _ _ _).mp t).1.1 rfl
    unfold wt Missing; grind
  rw [byX,exchange,byA]
  rw [addTotals,addTotals,diag,miss,fixedTot,l] at count
  omega

def externalCount (S : Config K) (xs U : List V) := num (outside xs U) (Outer S U)
def blockedCount (S : Config K) (xs U : List V) := num U (blocked S xs U)

theorem exactExtensions (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (len : xs.length=18) (u : U.Nodup) (l : U.length=4) (s : U ⊆ xs) :
    externalCount S xs U = 2 + blockedCount S xs U := by
  have size := outLen n u s
  let F := fun x d => wt (Internal S U d x)
  have h : tot (outside xs U) (fun x => wt (Outer S U x)+tot U (F x)) =
      tot (outside xs U) (fun _ => 1) :=
    Fan.equalSum _ _ _ (fun _ v => column S bad n ind len u l s v)
  have q : tot U (fun d => tot (outside xs U) (fun x => F x d)+wt (blocked S xs U d)) =
      tot U (fun _ => 3) :=
    Fan.equalSum _ _ _ (fun _ m => rowCount S bad n ind len u l s m)
  rw [addTotals,exchange,fixedTot] at h
  rw [addTotals,fixedTot,l] at q
  unfold externalCount blockedCount
  rw [numTot,numTot]
  unfold wt at h q
  omega

theorem extensionBounds (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (len : xs.length=18) (u : U.Nodup) (l : U.length=4) (s : U ⊆ xs) :
    2 ≤ externalCount S xs U ∧ externalCount S xs U ≤ 6 := by
  rw [exactExtensions S bad n ind len u l s]
  have z : (U.filter (testP (blocked S xs U))).length ≤ U.length := List.length_filter_le _ _
  change 2 ≤ 2+((U.filter (testP (blocked S xs U))).length:Int) ∧
    2+((U.filter (testP (blocked S xs U))).length:Int) ≤ 6
  omega

#print axioms exactExtensions
#print axioms extensionBounds

def turn : List V → List V
  | [a,b,c,d,e] => [e,a,b,c,d]
  | ys => ys

theorem turnPerm (ys : List V) : (turn ys).Perm ys := by
  match ys with
  | [a,b,c,d,e] => exact List.perm_cons_append_cons (l₁:=[a,b,c,d]) (l₂:=[]) (a:=e) (List.Perm.refl _)
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => exact List.Perm.refl _

theorem turnFive (ys : List V) : turn (turn (turn (turn (turn ys))))=ys := by
  match ys with
  | [a,b,c,d,e] | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => rfl

theorem turnSum (n : xs.Nodup) (F : List V → Int) :
    tot (draws 5 xs) (fun ys => F (turn ys)) = tot (draws 5 xs) F := by
  let ts := draws 5 xs
  have move (ys : List V) (m : ys ∈ ts) : turn ys ∈ ts := by
    obtain ⟨l,u,v⟩ := (drawMem _ _ _ n).mp m
    have e := turnPerm ys
    exact (drawMem _ _ _ n).mpr ⟨e.length_eq.trans l,e.symm.nodup u,e.subset.trans v⟩
  have nd : (ts.map turn).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply (drawND _ xs n).imp
    intro a b ne h
    apply ne
    have := congrArg (fun t => turn (turn (turn (turn t)))) h
    exact (turnFive a).symm.trans (this.trans (turnFive b))
  have p : (ts.map turn).Perm ts := by
    apply (List.perm_ext_iff_of_nodup nd (drawND _ _ n)).mpr
    intro ys
    constructor
    · intro m
      obtain ⟨v,h,rfl⟩ := List.mem_map.mp m
      exact move v h
    intro m
    exact List.mem_map.mpr ⟨_,move _ (move _ (move _ (move _ m))),turnFive ys⟩
  simpa only [tot,List.map_map,Function.comp_def,ts] using Config.permSum _ _ F p

def Center (S : Config K) (ys : List V) (x : V) := ∃ a b c d r, S.free ys x a b c d r
def lead (S : Config K) (ys : List V) := wt (Center S ys (ys.headD 0))

omit [IsCharP K 0] in
theorem moveCenter {ys zs : List V} (p : ys.Perm zs) (x : V) :
    Center S ys x ↔ Center S zs x := by
  unfold Center Config.free
  simp only [p.mem_iff]

theorem fiveSum (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (len : xs.length=18) {ys : List V} (m : ys ∈ draws 5 xs) :
    lead S ys + lead S (turn ys) + lead S (turn (turn ys)) +
      lead S (turn (turn (turn ys))) + lead S (turn (turn (turn (turn ys)))) = 1 := by
  obtain ⟨l,u,s⟩ := (drawMem _ _ _ n).mp m
  have cnt : tot ys (fun x => wt (Center S ys x)) = 1 := by
    obtain ⟨a,b,c,d,e,r,h⟩ := onlyVertex S bad ind s u l
    have ex : ∃ x ∈ ys, Center S ys x := ⟨a,(h.2.1 a).mpr (by simp),b,c,d,e,r,h⟩
    rw [singleCount _ u _ (by
      rintro i _ j _ ⟨_,_,_,_,_,v⟩ ⟨_,_,_,_,_,w⟩
      exact (uniqueCollision S bad n ind len s u l v w).1)]
    exact if_pos ex
  unfold lead
  simp only [moveCenter S (turnPerm _)]
  match ys with
  | [a,b,c,d,e] =>
    simp only [turn,List.headD_cons,tot,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cnt ⊢
    omega
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => simp at l

theorem pruneOutside (n : xs.Nodup) (U : List V) : (prune xs U).Perm (outside xs U) := by
  have aux (ys : List V) (m : ys.Nodup) (vs : List V) :
      (prune ys vs).Nodup ∧ ∀ i, i ∈ prune ys vs ↔ i ∈ ys ∧ i ∉ vs := by
    induction vs generalizing ys with
    | nil => simp [prune,m]
    | cons a vs ih =>
      obtain ⟨d,h⟩ := ih _ (m.erase a)
      refine ⟨d,fun i => ?_⟩
      rw [prune,h,m.mem_erase_iff,List.mem_cons]; grind
  obtain ⟨d,h⟩ := aux xs n U
  exact (List.perm_ext_iff_of_nodup d (show (outside xs U).Nodup from n.filter _)).mpr
    (fun i => (h i).trans outMem.symm)

theorem exactTotal (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (len : xs.length=18) : tot (draws 4 xs) (externalCount S xs) = 205632 := by
  let F := lead S
  let ts := draws 5 xs
  have sum : tot ts (fun ys => F ys + F (turn ys) + F (turn (turn ys)) +
      F (turn (turn (turn ys))) + F (turn (turn (turn (turn ys))))) = tot ts (fun _ => 1) :=
    Fan.equalSum _ _ _ (fun _ m => fiveSum S bad n ind len m)
  unfold ts at sum
  rw [addTotals,addTotals,addTotals,addTotals,
    turnSum n (fun v => F (turn (turn (turn v)))),turnSum n (fun v => F (turn (turn v))),
    turnSum n (fun v => F (turn v)),turnSum n F,fixedTot,drawLen,len] at sum
  have eq : tot (draws 4 xs) (externalCount S xs) = tot (draws 5 xs) F := by
    rw [← turnSum n F,show 5=4+1 by rfl,drawSplit xs 4]
    apply Fan.equalSum
    intro U m
    obtain ⟨l,_,_⟩ := (drawMem _ _ _ n).mp m
    unfold externalCount
    rw [numTot,Config.permSum _ _ _ (pruneOutside n U).symm]
    apply Fan.equalSum
    intro x _
    match U with
    | [a,b,c,d] => rfl
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at l
  rw [eq]
  simp only [fall] at sum
  omega

theorem proportions (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (len : xs.length=18) :
    14688 ≤ num (draws 4 xs) (fun U => externalCount S xs U=2) ∧
    14688 ≤ num (draws 4 xs) (fun U => 3 ≤ externalCount S xs U) := by
  let F := externalCount S xs
  let ts := draws 4 xs
  have b (U : List V) (m : U ∈ ts) : 2 ≤ F U ∧ F U ≤ 6 := by
    obtain ⟨l,u,s⟩ := (drawMem _ _ _ n).mp m
    exact extensionBounds S bad n ind len u l s
  have t : tot ts F=205632 := exactTotal S bad n ind len
  have k : ts.length=73440 := by unfold ts; rw [drawLen,len]; decide
  have low := mono ts (fun _ => 3) (fun U => F U + wt (F U=2))
    (by intro U m; have := b U m; unfold wt; split <;> omega)
  have high := mono ts F (fun U => 2+4*wt (3 ≤ F U))
    (by intro U m; have := b U m; unfold wt; split <;> omega)
  rw [fixedTot,k,addTotals,t] at low
  rw [addTotals,fixedTot,k,scale,t] at high
  change 14688 ≤ num ts (fun U => F U=2) ∧ 14688 ≤ num ts (fun U => 3 ≤ F U)
  rw [numTot,numTot]; unfold wt at low high; omega

#print axioms exactTotal
#print axioms proportions
end Extension
end
end Sites827.Rect
namespace Sites827.Rect
open Plane827 HullLoss827 Lean.Grind
noncomputable section
open Classical
set_option maxHeartbeats 1400000
variable {K : Type} [Field K] [IsCharP K 0]
namespace LocalFour
open Extension Rigid IndependentStudy Apex Leave
variable (S : Config K) {xs : List V} {r : K}
variable {U : List V} {a b c d x : V}

def centered (S : Config K) (xs U : List V) (a : V) :=
  tot (outside xs U) (fun y => wt (Center S (y::U) a))

theorem centerRow (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (len : xs.length=18) (u : U.Nodup) (l : U.length=4) (s : U ⊆ xs) (ma : a ∈ U) :
    centered S xs U a + tot U (fun d => wt (Missing S xs (face S U d) a d))=3 := by
  let F := fun y d => wt (S.tri a d y (face S U d))
  have eq : centered S xs U a = tot (outside xs U) (fun y => tot U (F y)) := by
    apply Fan.equalSum
    intro y my
    obtain ⟨m,no⟩ := outMem.mp my
    have sub : y::U ⊆ xs := by intro i z; rcases List.mem_cons.mp z with rfl|e; exact m; exact s e
    have data (d : V) (md : d ∈ U) (t : S.tri a d y (face S U d)) :
        ∃ b c, S.free (y::U) a b c d y (face S U d) := by
      obtain ⟨i,j,k,h⟩ := internalFree S ind u l s md my ⟨a,ma,t⟩
      have mi := s ((List.mem_cons.mp ((h.2.1 i).mpr (by simp))).resolve_left
        (by have z := h.1; simp at z; grind))
      have e := uniqueThird S ind mi (s ma) (S.rotate h.2.2.2.1) (S.rotate t)
      subst i; exact ⟨_,_,h⟩
    unfold F
    rw [singleCount _ u _ (by
      intro i mi j mj p q
      obtain ⟨b,c,h⟩ := data i mi p
      obtain ⟨b',c',g⟩ := data j mj q
      have e := (uniqueCollision S bad n ind len sub (List.nodup_cons.mpr ⟨no,u⟩)
        (by simp [l]) h g).2.1
      rw [e] at p
      exact uniqueThird S ind (s mi) (s mj) (swapEdge p) (swapEdge q))]
    apply congrArg wt; apply propext
    constructor
    · rintro ⟨b,c,d,e,r,h⟩
      have make (i j k : V) (g : S.free (y::U) a i j k y r) :
          ∃ d ∈ U, S.tri a d y (face S U d) := by
        obtain ⟨v,p⟩ := internalOfFree S u l no g
        obtain ⟨i',j',k',w⟩ := internalFree S ind u l s v my p
        have eq := (uniqueCollision S bad n ind len sub (List.nodup_cons.mpr ⟨no,u⟩)
          (by simp [l]) g w).2.1
        exact ⟨k,v,eq ▸ g.2.2.2.1⟩
      have z := (h.2.1 y).mp List.mem_cons_self
      simp at z
      rcases z with rfl|rfl|rfl|rfl|rfl
      · contradiction
      · exact make _ _ _ (turnFree S (S.reverse h))
      · exact make _ _ _ (S.reverse h)
      · exact make _ _ _ (turnFree S h)
      · exact make _ _ _ h
    rintro ⟨d,md,t⟩
    obtain ⟨b,c,h⟩ := data _ md t
    exact ⟨_,_,_,_,_,h⟩
  have byD : tot U (fun d => tot (outside xs U) (fun y => F y d)) =
      tot U (fun d => wt (has S xs (face S U d) a d)) := by
    apply Fan.equalSum
    intro d md
    unfold F
    rw [singleCount _ (show (outside xs U).Nodup from n.filter _) _
      (fun i mi j mj => uniqueThird S ind (outMem.mp mi).1 (outMem.mp mj).1)]
    apply congrArg wt; apply propext
    constructor
    · rintro ⟨y,h,t⟩; exact ⟨y,(outMem.mp h).1,t⟩
    rintro ⟨y,h,t⟩
    exact ⟨y,outMem.mpr ⟨h,outsideThird S ind u l s md ma t⟩,t⟩
  rw [eq,exchange,byD,← addTotals]
  have z : tot U (fun d => wt (d≠a))=3 := by
    rw [eraseTot _ _ ma]
    have w : tot (U.erase a) (fun d => wt (d≠a))=tot (U.erase a) (fun _ => 1) :=
      Fan.equalSum _ _ _ (fun d m => if_pos (u.mem_erase_iff.mp m).1)
    rw [w,fixedTot,List.length_erase_of_mem ma,l]; simp [wt]
  rw [← z]
  apply Fan.equalSum
  intro d _
  have no : ¬has S xs (face S U d) a a := by
    rintro ⟨c,_,t⟩; exact ((S.spec _ _ _ _).mp t).1.1 rfl
  unfold Missing wt; grind

theorem oneOld (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (len : xs.length=18) (ma : a ∈ xs) (mb : b ∈ xs) (mc : c ∈ xs)
    (g : Config.good a b c) (T : List V) (e : ∀ i, i ∈ T ↔ i ∈ [a,b,c]) :
    tot (outside xs T) (fun x => wt (Missing S xs (S.rad a c x) a b))=1 := by
  obtain ⟨r,mr,h,one⟩ := omittedColor S bad n ind len ma mb g.1
  obtain ⟨d,_,_,p⟩ := missingOne S bad n ind len ((colorsMem S xs).mp mr) a ma
  have act : has S xs r a c := by
    apply Classical.byContradiction; intro z
    exact g.2.2 ((p b mb h).trans (p c mc ⟨g.2.1,z⟩).symm)
  obtain ⟨y,my,t⟩ := act
  have u := ((S.spec _ _ _ _).mp t).1
  have by' : b≠y := by
    intro q; subst y
    exact h.2 ⟨c,mc,swapEdge t⟩
  have v : y ∈ outside xs T := by
    rw [outMem,e]; unfold Config.good at u; simp; grind
  have f (i : V) (mi : i ∈ outside xs T) (z : Missing S xs (S.rad a c i) a b) : i=y := by
    rw [outMem,e] at mi
    have q : S.tri a c i (S.rad a c i) :=
      (S.spec _ _ _ _).mpr ⟨by unfold Config.good; simp at mi; have := g.2.1; grind,rfl⟩
    have col := (colorsMem S xs).mpr (show Occurs S xs (S.rad a c i) from ⟨a,ma,c,mc,i,mi.1,q⟩)
    rw [one _ col z] at q
    exact uniqueThird S ind mi.1 my q t
  rw [singleCount _ (show (outside xs T).Nodup from n.filter _) _
    (fun i mi j mj p q => (f i mi p).trans (f j mj q).symm)]
  exact if_pos ⟨y,v,by rw [((S.spec _ _ _ _).mp t).2]; exact h⟩

theorem oneNew (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (len : xs.length=18) (ma : a ∈ xs) (mb : b ∈ xs) (mc : c ∈ xs)
    (g : Config.good a b c) :
    tot (outside xs [a,b,c]) (fun x => wt (Missing S xs (S.rad a b c) a x))=1 := by
  have t := (S.spec a b c (S.rad a b c)).mpr ⟨g,rfl⟩
  obtain ⟨y,my,h,p⟩ := missingOne S bad n ind len ⟨a,ma,b,mb,c,mc,t⟩ a ma
  have yb : y≠b := by rintro rfl; exact h.2 ⟨c,mc,t⟩
  have yc : y≠c := by rintro rfl; exact h.2 ⟨b,mb,swapEdge t⟩
  have v : y ∈ outside xs [a,b,c] := by
    have := h.1; rw [outMem]; simp; grind
  rw [singleCount _ (show (outside xs [a,b,c]).Nodup from n.filter _) _
    (fun i mi j mj q z => (p i (outMem.mp mi).1 q).trans (p j (outMem.mp mj).1 z).symm)]
  exact if_pos ⟨y,v,h⟩

theorem localCenter (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (len : xs.length=18) (ma : a ∈ xs) (mb : b ∈ xs) (mc : c ∈ xs)
    (g : Config.good a b c) :
    tot (outside xs [a,b,c]) (fun x => centered S xs (x::[a,b,c]) a) = 42 := by
  let ys := outside xs [a,b,c]
  have sub : [a,b,c] ⊆ xs := by intro i m; simp at m; grind
  have nd : [a,b,c].Nodup := by unfold Config.good at g; simp; grind
  have size := outLen n nd sub
  have e : tot ys (fun x => centered S xs (x::[a,b,c]) a +
      wt (Missing S xs (S.rad a b c) a x) +
      wt (Missing S xs (S.rad a c x) a b) +
      wt (Missing S xs (S.rad a b x) a c)) = tot ys (fun _ => 3) := by
    apply Fan.equalSum
    intro x m
    obtain ⟨mx,no⟩ := outMem.mp m
    have d := List.nodup_cons.mpr ⟨no,nd⟩
    have s : x::[a,b,c] ⊆ xs := by intro i u; rcases List.mem_cons.mp u with rfl|v; exact mx; exact sub v
    have w := centerRow S bad n ind len d rfl s (show a ∈ x::[a,b,c] by simp)
    have fx : face S [x,a,b,c] x=S.rad a b c := by simp [face]
    have fb : face S [x,a,b,c] b=S.rad a c x :=
      faceEq S d rfl (show [a,c,x,b].Nodup by simp at d ⊢; grind)
        (by intro i; simp; grind) ((S.spec _ _ _ _).mpr ⟨by unfold Config.good; simp at d; grind,rfl⟩)
    have fc : face S [x,a,b,c] c=S.rad a b x :=
      faceEq S d rfl (show [a,b,x,c].Nodup by simp at d ⊢; grind)
        (by intro i; simp; grind) ((S.spec _ _ _ _).mpr ⟨by unfold Config.good; simp at d; grind,rfl⟩)
    have z : wt (Missing S xs (face S [x,a,b,c] a) a a) = 0 := if_neg (fun h => h.1 rfl)
    simp only [tot,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,fx,fb,fc,z] at w
    omega
  have t := oneOld S bad n ind len ma mb mc g [a,b,c] (fun _ => Iff.rfl)
  have v := oneOld S bad n ind len ma mc mb ⟨g.2.1,g.1,g.2.2.symm⟩ [a,b,c] (by intro i; simp; grind)
  unfold ys at e
  rw [addTotals,addTotals,addTotals,t,v,oneNew S bad n ind len ma mb mc g,fixedTot] at e
  change _ + 3 = _ at size
  omega

omit [IsCharP K 0] in
theorem centerPerm {ys zs : List V} (p : ys.Perm zs) :
    centered S xs ys a = centered S xs zs a := by
  have eq : outside xs ys=outside xs zs := by
    unfold outside; rw [show (fun i => i ∉ ys) = (fun i => i ∉ zs) by funext i; simp [p.mem_iff]]
  unfold centered; rw [eq]
  apply Fan.equalSum
  intro i _
  rw [moveCenter S (p.cons i)]

theorem localAny (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (len : xs.length=18) (u : U.Nodup) (l : U.length=3) (s : U ⊆ xs) (ma : a ∈ U) :
    tot (outside xs U) (fun x => centered S xs (x::U) a) = 42 := by
  have p := List.perm_cons_erase ma
  have k := p.length_eq
  generalize U.erase a = vs at p k
  match vs with
  | [b,c] =>
    have g := p.nodup u
    have eq : outside xs U=outside xs [a,b,c] := by
      unfold outside; rw [show (fun i => i ∉ U) = (fun i => i ∉ [a,b,c]) by funext i; simp [p.mem_iff]]
    rw [eq,← localCenter S bad n ind len (s ma) (s (p.symm.subset (show b ∈ [a,b,c] by simp)))
      (s (p.symm.subset (show c ∈ [a,b,c] by simp))) (by unfold Config.good; simp at g; grind)]
    exact Fan.equalSum _ _ _ (fun x _ => centerPerm S (p.cons x))
  | [] | [_] | _::_::_::_ => simp [l] at k

omit [IsCharP K 0] in
theorem swapOutside (n : xs.Nodup) (U : List V) :
    tot (outside xs U) (fun x => centered S xs (x::U) x) =
    tot (outside xs U) (fun x => externalCount S xs (x::U)) := by
  let ys := outside xs U
  have d : ys.Nodup := n.filter _
  have p (x : V) : (ys.erase x).Perm (outside xs (x::U)) := by
    apply (List.perm_ext_iff_of_nodup (d.erase x) (show (outside xs (x::U)).Nodup from n.filter _)).mpr
    intro i; rw [d.mem_erase_iff,outMem]; rw [outMem,List.mem_cons]; grind
  let F := fun x y => if y=x then (0:Int) else wt (Center S (y::x::U) x)
  have f : tot ys (fun x => tot ys (F x)) =
      tot ys (fun x => centered S xs (x::U) x) := by
    apply Fan.equalSum
    intro x m
    rw [eraseTot _ _ m,show F x x=0 from if_pos rfl,Int.zero_add]
    unfold centered
    rw [← Config.permSum _ _ _ (p x)]
    apply Fan.equalSum
    intro y my
    exact if_neg (d.mem_erase_iff.mp my).1
  rw [exchange] at f
  change tot ys _ = tot ys _
  rw [← f]
  apply Fan.equalSum
  intro x m
  rw [eraseTot _ _ m,show F x x=0 from if_pos rfl,Int.zero_add]
  unfold externalCount
  rw [numTot,← Config.permSum _ _ _ (p x)]
  apply Fan.equalSum
  intro y my
  have e : y≠x := (d.mem_erase_iff.mp my).1
  unfold F; rw [if_neg e.symm,moveCenter S (List.Perm.swap y x U)]
  rfl

theorem splitFive (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (len : xs.length=18) (u : U.Nodup) (l : U.length=4) (s : U ⊆ xs) :
    externalCount S xs U + tot U (centered S xs U) = 14 := by
  let ys := outside xs U
  have eq : tot ys (fun y => wt (Outer S U y) +
      tot U (fun i => wt (Center S (y::U) i))) = tot ys (fun _ => 1) := by
    apply Fan.equalSum
    intro y my
    obtain ⟨m,no⟩ := outMem.mp my
    have d := List.nodup_cons.mpr ⟨no,u⟩
    have sub : y::U ⊆ xs := by intro i v; rcases List.mem_cons.mp v with rfl|e; exact m; exact s e
    change tot (y::U) (fun i => wt (Center S (y::U) i)) = 1
    obtain ⟨a,b,c,p,q,r,h⟩ := onlyVertex S bad ind sub d (by simp [l])
    have ex : ∃ i ∈ y::U, Center S (y::U) i := ⟨a,(h.2.1 a).mpr (by simp),b,c,p,q,r,h⟩
    rw [singleCount _ d _ (by
      rintro i _ j _ ⟨_,_,_,_,_,v⟩ ⟨_,_,_,_,_,w⟩
      exact (uniqueCollision S bad n ind len sub d (by simp [l]) v w).1)]
    exact if_pos ex
  rw [addTotals,exchange,fixedTot] at eq
  have size : ys.length=14 := by unfold ys; have := outLen n u s; omega
  rw [size] at eq
  unfold externalCount; rw [numTot]; simpa only [wt,ys,centered,Int.mul_one] using! eq

theorem triple42 (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (len : xs.length=18) (u : U.Nodup) (l : U.length=3) (s : U ⊆ xs) :
    tot (outside xs U) (fun x => externalCount S xs (x::U)) = 42 := by
  let ys := outside xs U
  let F := fun x i => centered S xs (x::U) i
  have v : tot ys (fun x => externalCount S xs (x::U) + (F x x + tot U (F x))) =
      tot ys (fun _ => 14) := by
    apply Fan.equalSum
    intro x m
    obtain ⟨mx,no⟩ := outMem.mp m
    exact splitFive S bad n ind len (List.nodup_cons.mpr ⟨no,u⟩) (by simp [l])
      (by intro i h; rcases List.mem_cons.mp h with rfl|q; exact mx; exact s q)
  have w : tot ys (fun x => tot U (F x)) = tot U (fun _ => 42) := by
    rw [exchange]
    exact Fan.equalSum _ _ _ (fun _ m => localAny S bad n ind len u l s m)
  have size : ys.length=15 := by unfold ys; have := outLen n u s; omega
  rw [addTotals,addTotals,w,fixedTot,fixedTot,size,l] at v
  unfold F ys at v
  rw [swapOutside S n] at v
  omega

theorem localDistribution (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (len : xs.length=18) (u : U.Nodup) (l : U.length=3) (s : U ⊆ xs) :
    tot (outside xs U) (fun x => blockedCount S xs (x::U)) = 12 ∧
    3 ≤ num (outside xs U) (fun x => externalCount S xs (x::U)=2) ∧
    3 ≤ num (outside xs U) (fun x => 3 ≤ externalCount S xs (x::U)) := by
  let F := fun x => externalCount S xs (x::U)
  let G := fun x => blockedCount S xs (x::U)
  let ys := outside xs U
  have k : ys.length=15 := by unfold ys; have := outLen n u s; omega
  have pair (x : V) (m : x ∈ ys) : F x = 2+G x ∧ 2 ≤ F x ∧ F x ≤ 6 := by
    obtain ⟨mx,no⟩ := outMem.mp m
    have d := List.nodup_cons.mpr ⟨no,u⟩
    have a : (x::U).length=4 := by simp [l]
    have b : x::U ⊆ xs := by intro i v; rcases List.mem_cons.mp v with rfl|e; exact mx; exact s e
    exact ⟨exactExtensions S bad n ind len d a b,extensionBounds S bad n ind len d a b⟩
  have t : tot ys F=42 := triple42 S bad n ind len u l s
  have e : tot ys F = tot ys (fun x => 2+G x) := Fan.equalSum _ _ _ (fun x m => (pair x m).1)
  have low := mono ys (fun _ => 3) (fun x => F x + wt (F x=2))
    (by intro x m; have := pair x m; unfold wt; split <;> omega)
  have high := mono ys F (fun x => 2+4*wt (3 ≤ F x))
    (by intro x m; have := pair x m; unfold wt; split <;> omega)
  rw [fixedTot,k,addTotals,t] at low
  rw [addTotals,fixedTot,k,scale,t] at high
  rw [t,addTotals,fixedTot,k] at e
  change tot ys G=12 ∧ 3 ≤ num ys (fun x => F x=2) ∧ 3 ≤ num ys (fun x => 3 ≤ F x)
  rw [numTot,numTot]; unfold wt at low high; omega

#print axioms triple42
#print axioms localDistribution
end LocalFour
end
end Sites827.Rect
namespace Sites827.Rect
open Plane827 HullLoss827 Lean.Grind
noncomputable section
open Classical
set_option maxHeartbeats 1400000
variable {K : Type} [Field K] [IsCharP K 0]
namespace Transfer
open LocalFour Extension Rigid IndependentStudy Apex Leave
variable (S : Config K) {xs : List V} {r : K}
variable {U : List V} {a b c d x : V}

-- Replace x in a face by its missing partner d at that face's radius.
def charge (S : Config K) (xs U : List V) (x d : V) :=
  Missing S xs (face S U d) x d

theorem incomingThree (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (len : xs.length=18) (u : U.Nodup) (l : U.length=3) (s : U ⊆ xs) :
    tot (outside xs U) (fun x => tot U (fun d => wt (charge S xs (x::U) x d))) = 3 := by
  let ys := outside xs U
  have t := triple42 S bad n ind len u l s
  rw [← swapOutside S n] at t
  have v : tot ys (fun x => centered S xs (x::U) x +
      tot U (fun d => wt (charge S xs (x::U) x d))) = tot ys (fun _ => 3) := by
    apply Fan.equalSum
    intro x m
    obtain ⟨mx,no⟩ := outMem.mp m
    have d := List.nodup_cons.mpr ⟨no,u⟩
    have sub : x::U ⊆ xs := by intro i v; rcases List.mem_cons.mp v with rfl|e; exact mx; exact s e
    have z := centerRow S bad n ind len d (by simp [l]) sub (List.mem_cons_self (a:=x))
    have q : wt (Missing S xs (face S (x::U) x) x x)=0 := if_neg (fun h => h.1 rfl)
    simp only [tot,List.map_cons,List.sum_cons,q,Int.zero_add] at z
    exact z
  have size : ys.length=15 := by unfold ys; have := outLen n u s; omega
  rw [addTotals,fixedTot,size] at v
  unfold ys at v; omega

theorem outgoingThree (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (len : xs.length=18) (u : U.Nodup) (l : U.length=3) (s : U ⊆ xs) :
    tot (outside xs U) (fun d => tot U (fun x => wt (charge S xs (d::U) x d))) = 3 := by
  rw [exchange]
  have z : tot U (fun _ => (1:Int))=3 := by rw [fixedTot,l]; rfl
  rw [← z]
  apply Fan.equalSum
  intro x mx
  have one (a b c : V) (g : Config.good a b c) (ma : a ∈ xs) (mb : b ∈ xs) (mc : c ∈ xs)
      (e : U.Perm [a,b,c]) :
      tot (outside xs U) (fun d => wt (charge S xs (d::U) a d))=1 := by
    have p : outside xs U=outside xs [a,b,c] := by
      unfold outside
      rw [show (fun i => i ∉ U) = (fun i => i ∉ [a,b,c]) by funext i; simp [e.mem_iff]]
    rw [← oneNew S bad n ind len ma mb mc g,← p]
    apply Fan.equalSum
    intro d v
    have no := (outMem.mp v).2
    have eq : face S (d::U) d = S.rad a b c := by
      apply faceEq S (List.nodup_cons.mpr ⟨no,u⟩) (by simp [l]) (a:=a) (b:=b) (c:=c)
      · have := e.nodup u
        rw [e.mem_iff] at no; simp at no this ⊢; grind
      · intro i; simp only [List.mem_cons,e.mem_iff]; simp; grind
      exact (S.spec _ _ _ _).mpr ⟨g,rfl⟩
    unfold charge; rw [eq]
  have p := List.perm_cons_erase mx
  have k := p.length_eq
  generalize U.erase x = vs at p k
  match vs with
  | [b,c] =>
    have g := p.nodup u
    exact one x b c (by unfold Config.good; simp at g; grind) (s mx)
      (s (p.symm.subset (by simp))) (s (p.symm.subset (by simp))) p
  | [] | [_] | _::_::_::_ => simp [l] at k

#print axioms incomingThree
#print axioms outgoingThree

theorem noReverse (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (len : xs.length=18) (u : U.Nodup) (l : U.length=4) (s : U ⊆ xs)
    (mx : x ∈ U) (md : d ∈ U) (h : charge S xs U x d) :
    ¬charge S xs U d x := by
  intro t
  obtain ⟨i,j,z,e,p⟩ := rootFace S u l md mx h.1
  have mi := s ((e i).mpr (by simp))
  have mj := s ((e j).mpr (by simp))
  have nd : [d,i,j,x].Nodup := by simp at z ⊢; grind
  have g : Config.good d i j := by unfold Config.good; simp at nd; grind
  obtain ⟨r,q⟩ := S.existence d i j g
  have w := faceEq S u l nd (by intro a; rw [e]; simp; grind) q
  unfold charge at t
  rw [w] at t
  obtain ⟨c,_,_,one⟩ := omittedColor S bad n ind len (s mx) (s md) h.1
  have f := one _ ((colorsMem S xs).mpr ⟨x,s mx,i,mi,j,mj,p⟩) h
  have k := one _ ((colorsMem S xs).mpr ⟨d,s md,i,mi,j,mj,q⟩)
    ⟨h.1,fun v => t.2 (hasSym S v)⟩
  rw [f] at p
  rw [k] at q
  exact h.1 (uniqueThird S ind (s mx) (s md) (S.rotate p) (S.rotate q))

theorem pairEight (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (len : xs.length=18) (mx : x ∈ xs) (md : d ∈ xs) (ne : x≠d) :
    ∃ r ∈ colors S xs, Missing S xs r x d ∧ sides (fun b c => S.tri x b c r) xs=8 ∧
      ∀ b ∈ xs, ∀ c ∈ xs, S.tri x b c r → [x,b,c,d].Nodup ∧ charge S xs [x,b,c,d] x d := by
  obtain ⟨r,mr,h,_⟩ := omittedColor S bad n ind len mx md ne
  refine ⟨r,mr,h,?_,?_⟩
  · let R := fun b c => S.tri x b c r
    have e := handshake R (fun _ _ h => swapEdge h)
      (fun b t => ((S.spec _ _ _ _).mp t).1.2.2 rfl) xs
    have q (ys : List V) : tot ys (fun b => tot xs (fun c => wt (R b c))) =
        (total (fun b => size (R b) xs) ys:Int) := by
      induction ys with
      | nil => rfl
      | cons b ys ih =>
        change tot xs (fun c => wt (R b c)) + tot ys (fun b => tot xs (fun c => wt (R b c))) = _
        rw [weightSize,ih,total,Int.natCast_add]
    have z := q xs
    unfold R at z e
    rw [row S n ind,degree16 S bad n ind len ((colorsMem S xs).mp mr) x mx,e] at z
    omega
  intro b mb c mc p
  have bd : b≠d := by rintro rfl; exact h.2 ⟨c,mc,p⟩
  have cd : c≠d := by rintro rfl; exact h.2 ⟨b,mb,swapEdge p⟩
  have g := ((S.spec _ _ _ _).mp p).1
  have nd : [x,b,c,d].Nodup := by unfold Config.good at g; simp; grind
  refine ⟨nd,?_⟩
  unfold charge
  rw [faceEq S nd rfl nd (fun _ => Iff.rfl) p]
  exact h

#print axioms noReverse
#print axioms pairEight
end Transfer
end
end Sites827.Rect
namespace Sites827.Rect
open Plane827 HullLoss827 Lean.Grind
noncomputable section
open Classical
set_option maxHeartbeats 1400000
variable {K : Type} [Field K] [IsCharP K 0]
namespace Binary
open Transfer LocalFour Extension Rigid IndependentStudy Apex Leave
variable (S : Config K) {xs : List V} {r : K}
variable {U : List V} {a b c d x : V}

def Small (S : Config K) (xs : List V) :=
  ∀ U : List V, U.Nodup → U.length=4 → U ⊆ xs → blockedCount S xs U ≤ 1

def remPair (xs : List V) (a b : V) := outside xs [a,b]

-- The ordered anchor a,b selects the missing partner of a at color abc.
def step (S : Config K) (xs : List V) (a b c d : V) :=
  Missing S xs (S.rad a b c) a d

def hits (S : Config K) (xs : List V) (a b c d : V) :=
  ∃ x ∈ [a,b,c], Missing S xs (S.rad a b c) x d

def Test (S : Config K) (xs : List V) :=
  ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → ∀ c ∈ remPair xs a b, ∀ d ∈ remPair xs a b,
    step S xs a b c d → ¬ hits S xs a b d c

theorem memR : c ∈ remPair xs a b ↔ c ∈ xs ∧ c≠a ∧ c≠b := by
  simp [remPair,outMem]

omit [IsCharP K 0] in
theorem revMiss (h : Missing S xs r a b) : Missing S xs r b a :=
  ⟨Ne.symm h.1,fun v => h.2 (hasSym S v)⟩

theorem actual (ab : a≠b) (mc : c ∈ remPair xs a b) : S.tri a b c (S.rad a b c) := by
  rw [memR] at mc
  exact (S.spec _ _ _ _).mpr ⟨⟨ab,Ne.symm mc.2.1,Ne.symm mc.2.2⟩,rfl⟩

theorem apart (mb : b ∈ xs) (ab : a≠b) (mc : c ∈ remPair xs a b)
    (h : step S xs a b c d) : c ≠ d := by
  rintro rfl
  exact h.2 ⟨b,mb,swapEdge (actual S ab mc)⟩

theorem permutation (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (len : xs.length=18) (ma : a ∈ xs) (mb : b ∈ xs) (ab : a≠b) :
    (remPair xs a b).length=16 ∧
    (∀ c ∈ remPair xs a b, ∃ d ∈ remPair xs a b, step S xs a b c d ∧ c≠d ∧
      ∀ e ∈ remPair xs a b, step S xs a b c e → e=d) ∧
    (∀ d ∈ remPair xs a b, ∃ c ∈ remPair xs a b, step S xs a b c d ∧
      ∀ e ∈ remPair xs a b, step S xs a b e d → e=c) := by
  refine ⟨?_,?_,?_⟩
  · have l := outLen n (show [a,b].Nodup by simp [ab])
      (show [a,b] ⊆ xs by simp [ma,mb])
    simp [remPair] at *
    omega
  · intro c mc
    have t := actual S ab mc
    have m := (memR.mp mc).1
    obtain ⟨d,md,h,one⟩ := missingOne S bad n ind len ⟨a,ma,b,mb,c,m,t⟩ a ma
    have db : d≠b := by rintro rfl; exact h.2 ⟨c,m,t⟩
    exact ⟨d,memR.mpr ⟨md,Ne.symm h.1,db⟩,h,apart S mb ab mc h,
      fun e me => one e (memR.mp me).1⟩
  intro d md
  obtain ⟨m,da,db⟩ := memR.mp md
  obtain ⟨s,ms,h,one⟩ := omittedColor S bad n ind len ma m (Ne.symm da)
  have ex : has S xs s a b := by
    apply Classical.byContradiction; intro v
    obtain ⟨j,_,_,w⟩ := missingOne S bad n ind len ((colorsMem S xs).mp ms) a ma
    exact db ((w d m h).trans (w b mb ⟨ab,v⟩).symm)
  obtain ⟨c,mc,t⟩ := ex
  obtain ⟨g,e⟩ := (S.spec _ _ _ _).mp t
  refine ⟨c,memR.mpr ⟨mc,Ne.symm g.2.1,Ne.symm g.2.2⟩,by unfold step; rw [e]; exact h,?_⟩
  intro y my p
  have ty := actual S ab my
  have yx := (memR.mp my).1
  have q := one _ ((colorsMem S xs).mpr ⟨a,ma,b,mb,y,yx,ty⟩) p
  rw [q] at ty
  exact uniqueThird S ind yx mc ty t

theorem target (u : U.Nodup) (l : U.length=4) (nd : [a,b,c,d].Nodup)
    (eq : ∀ t, t ∈ U ↔ t ∈ [a,b,c,d]) :
    blocked S xs U d ↔ hits S xs a b c d := by
  have g : Config.good a b c := by unfold Config.good; simp at nd; grind
  unfold blocked hits
  rw [faceEq S u l nd eq ((S.spec _ _ _ _).mpr ⟨g,rfl⟩)]
  constructor
  · rintro ⟨x,m,h⟩
    have := (eq x).mp m
    have := h.1
    exact ⟨x,by grind,revMiss S h⟩
  rintro ⟨x,m,h⟩
  exact ⟨x,(eq x).mpr (by grind),revMiss S h⟩

theorem oneTarget (u : U.Nodup) :
    blockedCount S xs U ≤ 1 ↔
      ∀ i ∈ U, ∀ j ∈ U, blocked S xs U i → blocked S xs U j → i=j := by
  unfold blockedCount
  rw [numTot]
  change tot U (fun x => wt (blocked S xs U x)) ≤ 1 ↔ _
  constructor
  · intro lim i mi j mj hi hj
    have nz : 0 ≤ tot ((U.erase i).erase j) (fun x => wt (blocked S xs U x)) := by
      rw [weightSize]; omega
    by_cases e : i=j
    · exact e
    rw [eraseTot U _ mi,eraseTot (U.erase i) _ (u.mem_erase_iff.mpr ⟨Ne.symm e,mj⟩),
      show wt (blocked S xs U i)=1 from if_pos hi,
      show wt (blocked S xs U j)=1 from if_pos hj] at lim
    omega
  intro one
  rw [singleCount U u _ one]
  unfold wt; split <;> omega

theorem necessary (h : Small S xs) : Test S xs := by
  intro a ma b mb ab c mc d md p t
  have cd := apart S mb ab mc p
  rw [memR] at mc md
  have u : [a,b,c,d].Nodup := by simp; grind
  have v : [a,b,d,c].Nodup := by simp; grind
  have s : [a,b,c,d] ⊆ xs := by simp [ma,mb,mc.1,md.1]
  have z := (oneTarget S u).mp (h _ u rfl s)
  apply cd
  exact z c (by simp) d (by simp)
    ((target S u rfl v (by intro i; simp; grind)).mpr t)
    ((target S u rfl u (fun _ => Iff.rfl)).mpr ⟨a,by simp,p⟩)

theorem forbid (test : Test S xs) (u : U.Nodup) (l : U.length=4) (s : U ⊆ xs)
    (ma : a ∈ U) (mc : c ∈ U) (md : d ∈ U) (ac : a≠c) (cd : c≠d)
    (p : charge S xs U a d) (q : blocked S xs U c) : False := by
  obtain ⟨i,j,nd,eq,t⟩ := rootFace S u l md ma p.1
  have v := (eq c).mp mc
  have ex : ∃ b, [a,b,c,d].Nodup ∧ (∀ x, x ∈ U ↔ x ∈ [a,b,c,d]) ∧
      S.tri a b c (face S U d) := by
    simp at nd v
    rcases (show c=i ∨ c=j by grind) with rfl|rfl
    · exact ⟨j,by simp; grind,by intro x; rw [eq]; simp; grind,swapEdge t⟩
    exact ⟨i,by simp; grind,eq,t⟩
  obtain ⟨b,w,e,f⟩ := ex
  have mb := (e b).mpr (by simp)
  have w' : [a,b,d,c].Nodup := by simp at w ⊢; grind
  have z := (target S u l w' (by intro x; rw [e]; simp; grind)).mp q
  have y : step S xs a b c d := by
    unfold step; rw [((S.spec _ _ _ _).mp f).2]; exact p
  simp at w
  exact test a (s ma) b (s mb) (by grind) c (memR.mpr ⟨s mc,by grind⟩)
    d (memR.mpr ⟨s md,by grind⟩) y z

theorem criterion (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (len : xs.length=18) : Small S xs ↔ Test S xs := by
  refine ⟨necessary S,?_⟩
  intro test U u l s
  apply (oneTarget S u).mpr
  intro c mc d md h g
  by_cases cd : c=d
  · exact cd
  obtain ⟨a,ma,p⟩ := g
  by_cases ac : a=c
  · subst a
    obtain ⟨b,mb,q⟩ := h
    by_cases bd : b=d
    · subst b
      exact False.elim (noReverse S bad n ind len u l s mc md (revMiss S p) (revMiss S q))
    exact False.elim (forbid S test u l s mb md mc bd (Ne.symm cd) (revMiss S q) ⟨c,mc,p⟩)
  exact False.elim (forbid S test u l s ma mc md ac cd (revMiss S p) h)

theorem zeros (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (len : xs.length=18) (test : Test S xs) (u : U.Nodup) (l : U.length=3) (s : U ⊆ xs) :
    num (outside xs U) (fun d => blockedCount S xs (d::U)=0) = 3 := by
  have sm := (criterion S bad n ind len).mpr test
  have z := (localDistribution S bad n ind len u l s).1
  have e : tot (outside xs U) (fun d => wt (blockedCount S xs (d::U)=0) +
      blockedCount S xs (d::U)) = tot (outside xs U) (fun _ => 1) := by
    apply Fan.equalSum
    intro d m
    obtain ⟨md,v⟩ := outMem.mp m
    have cap := sm (d::U) (List.nodup_cons.mpr ⟨v,u⟩) (by simp [l])
      (by intro i h; rcases List.mem_cons.mp h with rfl|g; exact md; exact s g)
    have pos : 0 ≤ blockedCount S xs (d::U) := by unfold blockedCount num; omega
    unfold wt; split <;> omega
  rw [addTotals,z,fixedTot] at e
  have sz := outLen n u s
  rw [numTot]
  unfold wt at e
  omega

#print axioms permutation
#print axioms criterion
#print axioms zeros
end Binary
end
end Sites827.Rect
namespace Sites827.Rect
open Plane827 HullLoss827 Lean.Grind
noncomputable section
open Classical
set_option maxHeartbeats 1400000
variable {K : Type} [Field K] [IsCharP K 0]
namespace Glue
open Binary Transfer LocalFour Extension Rigid IndependentStudy Apex Leave
variable (S : Config K) {xs : List V} {r : K}
variable {U : List V} {a b c d x : V}

-- Recover the color from the endpoint of a step.
def readColor (S : Config K) (xs : List V) (a d : V) (r : K) :=
  r ∈ colors S xs ∧ Missing S xs r a d

theorem decode (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (len : xs.length=18) (ma : a ∈ xs) (mb : b ∈ xs) (ab : a≠b)
    (mc : c ∈ remPair xs a b) (md : d ∈ xs) (p : step S xs a b c d) :
    readColor S xs a d r ↔ r=S.rad a b c := by
  have t := actual S ab mc
  have e : S.rad a b c ∈ colors S xs :=
    (colorsMem S xs).mpr ⟨a,ma,b,mb,c,(memR.mp mc).1,t⟩
  obtain ⟨k,_,_,one⟩ := omittedColor S bad n ind len ma md p.1
  exact ⟨fun h => (one _ h.1 h.2).trans (one _ e p).symm, by rintro rfl; exact ⟨e,p⟩⟩

-- The three directed pair permutations encode the same color.
theorem agree (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (len : xs.length=18) (ma : a ∈ xs) (mb : b ∈ xs) (ab : a≠b)
    (mc : c ∈ remPair xs a b) {i j k : V} (mi : i ∈ xs) (mj : j ∈ xs) (mk : k ∈ xs)
    (p : step S xs a b c i) (q : step S xs b c a j) (w : step S xs c a b k) :
    (readColor S xs a i r ∧ readColor S xs b j r ∧ readColor S xs c k r) ↔
      r=S.rad a b c := by
  have t := actual S ab mc
  obtain ⟨m,ca,cb⟩ := memR.mp mc
  rw [decode S bad n ind len ma mb ab mc mi p,
      decode S bad n ind len mb m cb.symm (memR.mpr ⟨ma,ab,ca.symm⟩) mj q,
      decode S bad n ind len m ma ca (memR.mpr ⟨mb,cb.symm,ab.symm⟩) mk w,
      ((S.spec _ _ _ _).mp (S.rotate t)).2,
      ((S.spec _ _ _ _).mp (S.rotate (S.rotate t))).2]
  simp

-- Row a,b at input x points to c via the partner of x itself.
def moving (S : Config K) (xs : List V) (a b c x : V) :=
  Missing S xs (S.rad a b x) x c

def incoming (S : Config K) (xs : List V) (a b c : V) :=
  num (outside xs [a,b,c]) (moving S xs a b c)

theorem faceMoving (u : U.Nodup) (l : U.length=4) (nd : [a,b,x,c].Nodup)
    (eq : ∀ t, t ∈ U ↔ t ∈ [a,b,x,c]) :
    charge S xs U x c = moving S xs a b c x := by
  have g : Config.good a b x := by unfold Config.good; simp at nd; grind
  unfold moving charge
  rw [faceEq S u l nd eq ((S.spec _ _ _ _).mpr ⟨g,rfl⟩)]

theorem balance (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (len : xs.length=18) (u : [a,b,c].Nodup) (s : [a,b,c] ⊆ xs) :
    incoming S xs a b c + incoming S xs a c b + incoming S xs b c a = 3 := by
  have e := incomingThree S bad n ind len u rfl s
  have h : outside xs [a,c,b] = outside xs [a,b,c] := by
    unfold outside; congr 1; funext i; simp [testP]; grind
  have j : outside xs [b,c,a] = outside xs [a,b,c] := by
    unfold outside; congr 1; funext i; simp [testP]; grind
  unfold incoming
  rw [h,j,numTot,numTot,numTot,← addTotals,← addTotals,← e]
  apply Fan.equalSum
  intro x mx
  have z := (outMem.mp mx).2
  have v := List.nodup_cons.mpr ⟨z,u⟩
  have f := faceMoving S (xs:=xs) v rfl (show [a,b,x,c].Nodup by simp at v ⊢; grind)
    (by intro i; simp; grind)
  have g := faceMoving S (xs:=xs) v rfl (show [a,c,x,b].Nodup by simp at v ⊢; grind)
    (by intro i; simp; grind)
  have k := faceMoving S (xs:=xs) v rfl (show [b,c,x,a].Nodup by simp at v ⊢; grind)
    (by intro i; simp; grind)
  simp only [tot,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,f,g,k,wt]
  omega

theorem budget (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (len : xs.length=18) (u : [a,b,c].Nodup) (s : [a,b,c] ⊆ xs) :
    incoming S xs a b c + incoming S xs a c b ≤ 3 := by
  have e := balance S bad n ind len u s
  have pos : 0 ≤ incoming S xs b c a := by unfold incoming num; omega
  omega

-- Compare the two rows at the same external input, with different targets.
def Separated (S : Config K) (xs : List V) :=
  ∀ a b c x : V, [a,b,c,x].Nodup → [a,b,c,x] ⊆ xs →
    hits S xs a b x c → ¬hits S xs a c x b

theorem swapInput (g : Config.good a b c) :
    hits S xs a b c d → hits S xs a c b d := by
  rintro ⟨i,m,h⟩
  have t := swapEdge ((S.spec _ _ _ _).mpr ⟨g,rfl⟩)
  refine ⟨i,by simp at m ⊢; grind,?_⟩
  rw [((S.spec _ _ _ _).mp t).2]
  exact h

theorem separated_iff (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (len : xs.length=18) : Small S xs ↔ Separated S xs := by
  constructor
  · intro sm a b c x nd s h g
    have one := (oneTarget S nd).mp (sm _ nd rfl s)
    have f := (target S nd rfl (show [a,b,x,c].Nodup by simp at nd ⊢; grind)
      (by intro i; simp; grind)).mpr h
    have k := (target S nd rfl (show [a,c,x,b].Nodup by simp at nd ⊢; grind)
      (by intro i; simp; grind)).mpr g
    have := one c (by simp) b (by simp) f k
    simp at nd; grind
  intro sep
  apply (criterion S bad n ind len).mpr
  intro a ma b mb ab c mc d md p h
  have cd := apart S mb ab mc p
  have i := ((S.spec _ _ _ _).mp (actual S ab mc)).1
  have j := ((S.spec _ _ _ _).mp (actual S ab md)).1
  rw [memR] at mc md
  exact sep a c d b (by simp; grind) (by simp [ma,mb,mc.1,md.1])
    (swapInput S i ⟨a,by simp,p⟩) (swapInput S j h)

#print axioms agree
#print axioms balance
#print axioms budget
#print axioms separated_iff
end Glue
end
end Sites827.Rect
namespace Sites827.Rect
open Plane827 HullLoss827 Lean.Grind
noncomputable section
open Classical
set_option maxHeartbeats 1400000
variable {K : Type} [Field K] [IsCharP K 0]
namespace Coupling
open Glue Binary Transfer LocalFour Extension Rigid IndependentStudy Apex Leave
variable (S : Config K) {xs : List V} {r : K}
variable {U : List V} {a b c d x : V}

-- Incoming replacements through the face U minus d, from outside all of U.
def flow (S : Config K) (xs U : List V) (d : V) :=
  tot (outside xs U) (fun x =>
    tot (U.erase d) (fun i => wt (charge S xs (x::U.erase d) x i)))

theorem faceLink (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (len : xs.length=18) (u : U.Nodup) (l : U.length=4) (s : U ⊆ xs) (md : d ∈ U) :
    flow S xs U d = centered S xs U d := by
  let T := U.erase d
  have t : T.Nodup := u.erase d
  have sub : T ⊆ xs := List.Subset.trans List.erase_subset s
  have sz : T.length=3 := by unfold T; rw [List.length_erase_of_mem md,l]
  have h := incomingThree S bad n ind len t sz sub
  have k := centerRow S bad n ind len u l s md
  have mem : ∀ i, i ∈ T ↔ i≠d ∧ i ∈ U := fun _ => u.mem_erase_iff
  have m : d ∈ outside xs T := outMem.mpr ⟨s md,by simp [mem]⟩
  have nd : (outside xs T).Nodup := n.filter _
  have p : ((outside xs T).erase d).Perm (outside xs U) := by
    apply (List.perm_ext_iff_of_nodup (nd.erase d)
      (show (outside xs U).Nodup from n.filter _)).mpr
    intro i
    rw [nd.mem_erase_iff,outMem,outMem,mem]; grind
  have eq (i : V) : i ∈ d::T ↔ i ∈ U := by rw [List.mem_cons,mem]; grind
  have v := List.nodup_cons.mpr ⟨(outMem.mp m).2,t⟩
  have z : tot T (fun i => wt (charge S xs (d::T) d i)) =
      tot T (fun i => wt (Missing S xs (face S U i) d i)) := by
    apply Fan.equalSum
    intro i mi
    obtain ⟨a,b,c,w,e,r⟩ := faceData S u l ((mem i).mp mi).2
    unfold charge
    rw [faceEq S v (by simp [sz]) w (fun j => (eq j).trans (e j)) r]
  have zero : wt (Missing S xs (face S U d) d d)=0 := if_neg (fun h => h.1 rfl)
  rw [eraseTot _ _ m,Config.permSum _ _ _ p,z] at h
  rw [eraseTot _ _ md,zero] at k
  unfold flow
  unfold T at h
  omega

theorem fourFaces (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (len : xs.length=18) (u : U.Nodup) (l : U.length=4) (s : U ⊆ xs) :
    tot U (flow S xs U) + blockedCount S xs U = 12 := by
  have e : tot U (flow S xs U) = tot U (centered S xs U) :=
    Fan.equalSum _ _ _ (fun _ md => faceLink S bad n ind len u l s md)
  have := splitFive S bad n ind len u l s
  have := exactExtensions S bad n ind len u l s
  omega

theorem profile (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (len : xs.length=18) (sm : Small S xs)
    (u : U.Nodup) (l : U.length=4) (s : U ⊆ xs) (md : d ∈ U) :
    flow S xs U d = 2 ∨ flow S xs U d = 3 := by
  rw [faceLink S bad n ind len u l s md]
  have k := centerRow S bad n ind len u l s md
  have one := (oneTarget S u).mp (sm U u l s)
  rw [singleCount U u _ (fun i mi j mj p q => one i mi j mj
    ⟨d,md,revMiss S p⟩ ⟨d,md,revMiss S q⟩)] at k
  unfold wt at k
  split at k <;> omega
#print axioms faceLink
#print axioms fourFaces
#print axioms profile
end Coupling
end
end Sites827.Rect
namespace Sites827.Rect
open Plane827 HullLoss827 Lean.Grind
noncomputable section
open Classical
set_option maxHeartbeats 1400000
variable {K : Type} [Field K] [IsCharP K 0]
namespace Cross
open Coupling Glue Binary Transfer LocalFour Extension Rigid IndependentStudy Apex Leave
variable (S : Config K) {xs : List V} {r : K}
variable {U : List V} {a b c d x : V}
variable {y : V}

def visible (S : Config K) (a b c x y : V) :=
  wt (S.rad a b x = S.rad a c y) + wt (S.rad a b x = S.rad b c y) +
  wt (S.rad a c x = S.rad a b y) + wt (S.rad a c x = S.rad b c y) +
  wt (S.rad b c x = S.rad a b y) + wt (S.rad b c x = S.rad a c y)

theorem swapAB (g : Config.good a b x) : S.rad b a x = S.rad a b x :=
  ((S.spec _ _ _ _).mp (swapEdge (S.rotate ((S.spec _ _ _ _).mpr ⟨g,rfl⟩)))).2

theorem crossCap (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (len : xs.length=18) (u : [a,b,c,x,y].Nodup) (s : [a,b,c,x,y] ⊆ xs) :
    visible S a b c x y ≤ 1 := by
  let L := [a,b,c,x,y]
  have no : ¬ S.bad L := by
    rintro ⟨i,j,k,p,r,w,q,ne,f,g⟩
    exact ne (uniqueThird S ind (s w.2.2) (s q) f g)
  obtain ⟨i,j,k,p,q,r,h⟩ := onlyVertex S bad ind s u rfl
  have tag (a b c x y : V) (nd : [a,b,c,x,y].Nodup) (sub : [a,b,c,x,y] ⊆ L)
      (e : S.rad a b x = S.rad a c y) : i=a ∧ r=S.rad a b x := by
    simp at nd
    have t := (S.spec a b x (S.rad a b x)).mpr ⟨by unfold Config.good; grind,rfl⟩
    have g := (S.spec a c y (S.rad a b x)).mpr ⟨by unfold Config.good; grind,e.symm⟩
    have z := S.clean rfl no t g (by intro w mw; apply sub; simp at mw ⊢; grind)
      (by unfold Config.different; simp; grind)
    have w := uniqueCollision S bad n ind len s u rfl h z
    exact ⟨w.1,w.2.1⟩
  have ne (a b : V) (gx : Config.good a b x) (gy : Config.good a b y) :
      S.rad a b x ≠ S.rad a b y := by
    intro e
    have := uniqueThird S ind (s (show x ∈ L by simp [L])) (s (show y ∈ L by simp [L]))
      ((S.spec a b x _).mpr ⟨gx,rfl⟩) ((S.spec a b y _).mpr ⟨gy,e.symm⟩)
    simp at u; grind
  have ab := ne a b (by unfold Config.good; simp at u; grind) (by unfold Config.good; simp at u; grind)
  have ac := ne a c (by unfold Config.good; simp at u; grind) (by unfold Config.good; simp at u; grind)
  have t1 := tag a b c x y u (fun _ m => m)
  have t2 := tag a b c y x (by simp at u ⊢; grind) (by simp [L])
  have t3 := tag b a c x y (by simp at u ⊢; grind) (by simp [L])
  have t4 := tag b a c y x (by simp at u ⊢; grind) (by simp [L])
  have t5 := tag c a b x y (by simp at u ⊢; grind) (by simp [L])
  have t6 := tag c a b y x (by simp at u ⊢; grind) (by simp [L])
  have flip (a b z : V) (g : Config.good a b z) := swapAB S g
  simp at u
  rw [flip a b x (by unfold Config.good; grind)] at t3
  rw [flip a b y (by unfold Config.good; grind)] at t4
  rw [flip a c x (by unfold Config.good; grind),flip b c y (by unfold Config.good; grind)] at t5
  rw [flip a c y (by unfold Config.good; grind),flip b c x (by unfold Config.good; grind)] at t6
  unfold visible wt
  grind

-- A row on the fifteen external sites omits its edge color and the face color.
def Data (xs : List V) (palette : List K) (f : V → K) (r k : K) :=
  k ∈ palette ∧ k≠r ∧
  (∀ x ∈ xs, f x ∈ palette ∧ f x≠r ∧ f x≠k) ∧
  (∀ s ∈ palette, s≠r → s≠k → ∃ x ∈ xs, f x=s) ∧
  (∀ x ∈ xs, ∀ y ∈ xs, f x=f y → x=y)

theorem rowData (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (len : xs.length=18) (t : S.tri a b c r)
    (s : [a,b,c] ⊆ xs) (e : ∀ i, i ∈ U ↔ i ∈ [a,b,c]) :
    ∃ k, Missing S xs k a b ∧ Data (outside xs U) (colors S xs) (S.rad a b) r k := by
  have g := ((S.spec _ _ _ _).mp t).1
  have ma := s (show a ∈ [a,b,c] by simp)
  have mb := s (show b ∈ [a,b,c] by simp)
  have mc := s (show c ∈ [a,b,c] by simp)
  obtain ⟨k,mk,h,one⟩ := omittedColor S bad n ind len ma mb g.1
  have tri (x : V) (mx : x ∈ outside xs U) : S.tri a b x (S.rad a b x) := by
    have := (outMem.mp mx).2
    rw [e] at this
    exact (S.spec _ _ _ _).mpr ⟨by unfold Config.good at *; simp at this; grind,rfl⟩
  refine ⟨k,h,mk,?_,?_,?_,?_⟩
  · intro eq; subst k; exact h.2 ⟨c,mc,t⟩
  · intro x mx
    have m := (outMem.mp mx).1
    have z := tri x mx
    refine ⟨(colorsMem S xs).mpr ⟨a,ma,b,mb,x,m,z⟩,?_,?_⟩
    · intro w; rw [w] at z
      exact (outMem.mp mx).2 ((e x).mpr (by rw [uniqueThird S ind m mc z t]; simp))
    intro w; rw [w] at z
    exact h.2 ⟨x,m,z⟩
  · intro v mv vr vk
    have ex : has S xs v a b := by
      apply Classical.byContradiction; intro no
      exact vk (one v mv ⟨g.1,no⟩)
    obtain ⟨x,mx,p⟩ := ex
    obtain ⟨gx,q⟩ := (S.spec _ _ _ _).mp p
    have xc : x≠c := by
      intro eq; subst x; exact vr (q.symm.trans ((S.spec _ _ _ _).mp t).2)
    exact ⟨x,outMem.mpr ⟨mx,by rw [e]; unfold Config.good at gx; simp; grind⟩,q⟩
  intro x mx y my eq
  have z := tri x mx
  rw [eq] at z
  exact uniqueThird S ind (outMem.mp mx).1 (outMem.mp my).1 z (tri y my)

omit [Field K] [IsCharP K 0] in
theorem overlap {P : List K} {f g : V → K} {k l : K}
    (n : U.Nodup) (len : U.length=15)
    (p : Data U P f r k) (q : Data U P g r l) (ne : k≠l) :
    tot U (fun x => tot U (fun y => wt (f x = g y))) = 14 := by
  have z : tot U (fun x => tot U (fun y => wt (f x = g y)) + wt (f x=l)) =
      tot U (fun _ => 1) := by
    apply Fan.equalSum
    intro x mx
    rw [singleCount U n _ (fun i mi j mj h u => q.2.2.2.2 i mi j mj (h.symm.trans u))]
    by_cases h : f x=l
    · have none : ¬∃ y ∈ U, f x=g y := by
        rintro ⟨y,my,e⟩
        exact (q.2.2.1 y my).2.2 (e.symm.trans h)
      unfold wt; rw [if_neg none,if_pos h]; rfl
    obtain ⟨m,v,_⟩ := p.2.2.1 x mx
    obtain ⟨y,my,j⟩ := q.2.2.2.1 _ m v h
    unfold wt; rw [if_pos (show ∃ y ∈ U, f x=g y from ⟨y,my,j.symm⟩),if_neg h]; rfl
  rw [addTotals,fixedTot,len,singleCount U n _ (fun i mi j mj h u =>
    p.2.2.2.2 i mi j mj (h.trans u.symm))] at z
  have w := p.2.2.2.1 l q.1 q.2.1 ne.symm
  rw [show wt (∃ i ∈ U, f i=l)=1 from if_pos w] at z
  omega

theorem rows (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (len : xs.length=18) (u : [a,b,c].Nodup) (s : [a,b,c] ⊆ xs) :
    ∃ r k l m, k≠l ∧ k≠m ∧ l≠m ∧
      Data (outside xs [a,b,c]) (colors S xs) (S.rad a b) r k ∧
      Data (outside xs [a,b,c]) (colors S xs) (S.rad a c) r l ∧
      Data (outside xs [a,b,c]) (colors S xs) (S.rad b c) r m ∧
      Missing S xs k a b ∧ Missing S xs l a c ∧ Missing S xs m b c := by
  simp at u s
  obtain ⟨r,t⟩ := S.existence a b c (by unfold Config.good; grind)
  obtain ⟨k,h,p⟩ := rowData S bad n ind len t (by simp; grind) (U:=[a,b,c]) (fun _ => Iff.rfl)
  obtain ⟨l,i,q⟩ := rowData S bad n ind len (swapEdge t) (by simp; grind) (U:=[a,b,c])
    (by intro j; simp; grind)
  obtain ⟨m,j,w⟩ := rowData S bad n ind len (S.rotate t) (by simp; grind) (U:=[a,b,c])
    (by intro j; simp; grind)
  have diff {v y z : V} {e f : K} (me : e ∈ colors S xs) (mv : v ∈ xs)
      (my : y ∈ xs) (mz : z ∈ xs) (yz : y≠z) (g : Missing S xs e v y)
      (h : Missing S xs f v z) : e≠f := by
    rintro rfl
    obtain ⟨d,_,_,one⟩ := missingOne S bad n ind len ((colorsMem S xs).mp me) v mv
    exact yz ((one y my g).trans (one z mz h).symm)
  exact ⟨r,k,l,m,diff p.1 (by grind) (by grind) (by grind) (by grind) h i,
    diff p.1 (by grind) (by grind) (by grind) (by grind) (revMiss S h) j,
    diff q.1 (by grind) (by grind) (by grind) (by grind) (revMiss S i) (revMiss S j),
    p,q,w,h,i,j⟩

theorem fortyTwo (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (len : xs.length=18) (u : [a,b,c].Nodup) (s : [a,b,c] ⊆ xs) :
    tot (outside xs [a,b,c]) (fun x =>
      tot (outside xs [a,b,c]) (visible S a b c x)) = 2*42 := by
  obtain ⟨r,k,l,m,kl,km,lm,p,q,w,_⟩ := rows S bad n ind len u s
  have nd : (outside xs [a,b,c]).Nodup := n.filter _
  have sz : (outside xs [a,b,c]).length = 15 := by
    have := outLen n u s; simp at this; omega
  unfold visible
  simp only [addTotals]
  rw [overlap nd sz p q kl,overlap nd sz p w km,overlap nd sz q p kl.symm,
    overlap nd sz q w lm,overlap nd sz w p km.symm,overlap nd sz w q lm.symm]
  rfl

omit [Field K] [IsCharP K 0] in
theorem leg {P : List K} {g : V → K} {k v : K}
    (n : U.Nodup) (q : Data U P g r k) (mv : v ∈ P) (vr : v≠r) :
    tot U (fun y => wt (v = g y)) + wt (v=k) = 1 := by
  rw [singleCount U n _ (fun i mi j mj h u => q.2.2.2.2 i mi j mj (h.symm.trans u))]
  by_cases h : v=k
  · have none : ¬∃ y ∈ U, v=g y := by
      rintro ⟨y,my,e⟩
      exact (q.2.2.1 y my).2.2 (e.symm.trans h)
    unfold wt; rw [if_neg none,if_pos h]; rfl
  obtain ⟨y,my,j⟩ := q.2.2.2.1 _ mv vr h
  unfold wt; rw [if_pos (show ∃ y ∈ U, v=g y from ⟨y,my,j.symm⟩),if_neg h]; rfl

theorem splitBlock (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (len : xs.length=18) (u : U.Nodup) (sz : U.length=4) (s : U ⊆ xs)
    (v : [a,b,x,c].Nodup) (e : ∀ i, i ∈ U ↔ i ∈ [a,b,x,c])
    (t : S.tri a b x r) {k l : K}
    (p : k ∈ colors S xs) (q : l ∈ colors S xs)
    (h : Missing S xs k a c) (j : Missing S xs l b c) :
    wt (blocked S xs U c) = wt (r=k) + wt (r=l) + wt (charge S xs U x c) := by
  have ma := s ((e a).mpr (by simp))
  have mb := s ((e b).mpr (by simp))
  have mc := s ((e c).mpr (by simp))
  have mx := s ((e x).mpr (by simp))
  have mr := (colorsMem S xs).mpr ⟨a,ma,b,mb,x,mx,t⟩
  have one (i : V) (mi : i ∈ xs) {z : K} (mz : z ∈ colors S xs)
      (g : Missing S xs z i c) : Missing S xs r i c = (r=z) := by
    obtain ⟨_,_,_,uniq⟩ := omittedColor S bad n ind len mi mc g.1
    exact propext ⟨fun f => (uniq _ mr f).trans (uniq _ mz g).symm, by rintro rfl; exact g⟩
  obtain ⟨_,_,_,uniq⟩ := missingOne S bad n ind len ((colorsMem S xs).mp mr) c mc
  have unique (i : V) (mi : i ∈ [a,b,x]) (y : V) (my : y ∈ [a,b,x])
      (f : Missing S xs r i c) (g : Missing S xs r y c) : i=y := by
    exact (uniq i (s ((e i).mpr (by grind))) (revMiss S f)).trans
      (uniq y (s ((e y).mpr (by grind))) (revMiss S g)).symm
  have nd : [a,b,x].Nodup := by simp at v ⊢; grind
  have z := singleCount [a,b,x] nd (fun i => Missing S xs r i c) unique
  rw [target S u sz v e]
  unfold Binary.hits charge
  rw [faceEq S u sz v e t,((S.spec _ _ _ _).mp t).2,← z]
  simp only [tot,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,one a ma p h,one b mb q j]
  omega

theorem degreeEq (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (len : xs.length=18) (u : U.Nodup) (sz : U.length=4) (s : U ⊆ xs)
    (v : [a,b,c,x].Nodup) (e : ∀ i, i ∈ U ↔ i ∈ [a,b,c,x]) :
    tot (outside xs [a,b,c]) (visible S a b c x) + blockedCount S xs U +
      centered S xs U x = 9 + wt (blocked S xs U x) := by
  have t : [a,b,c].Nodup := by simp at v ⊢; grind
  have sub : [a,b,c] ⊆ xs := by intro i mi; exact s ((e i).mpr (by grind))
  have mx := (e x).mpr (by simp)
  have ext : x ∈ outside xs [a,b,c] := outMem.mpr ⟨s mx,by simp at v ⊢; grind⟩
  obtain ⟨r,k,l,m,kl,km,lm,p,q,w,h,i,j⟩ := rows S bad n ind len t sub
  have ab := (S.spec a b x _).mpr ⟨by unfold Config.good; simp at v; grind,rfl⟩
  have ac := (S.spec a c x _).mpr ⟨by unfold Config.good; simp at v; grind,rfl⟩
  have bc := (S.spec b c x _).mpr ⟨by unfold Config.good; simp at v; grind,rfl⟩
  have zc := splitBlock S bad n ind len u sz s
    (show [a,b,x,c].Nodup by simp at v ⊢; grind) (by intro y; rw [e]; simp; grind)
    ab q.1 w.1 i j
  have zb := splitBlock S bad n ind len u sz s
    (show [a,c,x,b].Nodup by simp at v ⊢; grind) (by intro y; rw [e]; simp; grind)
    ac p.1 w.1 h (revMiss S j)
  have za := splitBlock S bad n ind len u sz s
    (show [b,c,x,a].Nodup by simp at v ⊢; grind) (by intro y; rw [e]; simp; grind)
    bc p.1 q.1 (revMiss S h) (revMiss S i)
  have per := (List.perm_ext_iff_of_nodup u v).mpr e
  have blocks : blockedCount S xs U = tot [a,b,c,x] (fun d => wt (blocked S xs U d)) := by
    unfold blockedCount; rw [numTot]; exact Config.permSum _ _ _ per
  have cr := centerRow S bad n ind len u sz s mx
  rw [Config.permSum _ _ _ per] at cr
  have xx : wt (Missing S xs (face S U x) x x)=0 := if_neg (fun f => f.1 rfl)
  simp only [tot,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,xx] at blocks cr
  unfold charge at za zb zc
  have nd : (outside xs [a,b,c]).Nodup := n.filter _
  obtain ⟨pf,pr,_⟩ := p.2.2.1 x ext
  obtain ⟨qf,qr,_⟩ := q.2.2.1 x ext
  obtain ⟨wf,wr,_⟩ := w.2.2.1 x ext
  have pq := leg nd q pf pr
  have pw := leg nd w pf pr
  have qp := leg nd p qf qr
  have qw := leg nd w qf qr
  have wp := leg nd p wf wr
  have wq := leg nd q wf wr
  unfold visible
  simp only [addTotals]
  omega

theorem symmVisible : visible S a b c x y = visible S a b c y x := by
  have z (i j : K) : wt (i=j) = wt (j=i) := congrArg wt (propext eq_comm)
  unfold visible
  rw [z (S.rad a b x) (S.rad a c y), z (S.rad a b x) (S.rad b c y),
    z (S.rad a c x) (S.rad a b y), z (S.rad a c x) (S.rad b c y),
    z (S.rad b c x) (S.rad a b y), z (S.rad b c x) (S.rad a c y)]
  omega

theorem diagonal (ind : Independent S xs) (u : [a,b,c,x].Nodup) (s : [a,b,c] ⊆ xs) :
    visible S a b c x x = 0 := by
  simp at u s
  have ab := (S.spec a b x _).mpr ⟨by unfold Config.good; grind,rfl⟩
  have ac := (S.spec a c x _).mpr ⟨by unfold Config.good; grind,rfl⟩
  have bc := (S.spec b c x _).mpr ⟨by unfold Config.good; grind,rfl⟩
  have e : S.rad a b x ≠ S.rad a c x := by
    intro w; rw [w] at ab
    exact (show b≠c by grind) (uniqueThird S ind (by grind) (by grind) (swapEdge ab) (swapEdge ac))
  have f : S.rad a b x ≠ S.rad b c x := by
    intro w; rw [w] at ab
    exact (show a≠c by grind) (uniqueThird S ind (by grind) (by grind) (S.rotate ab) (swapEdge bc))
  have g : S.rad a c x ≠ S.rad b c x := by
    intro w; rw [w] at ac
    exact (show a≠b by grind) (uniqueThird S ind (by grind) (by grind) (S.rotate ac) (S.rotate bc))
  simp [visible,wt,e,f,g,e.symm,f.symm,g.symm]

-- Number of unordered matches after removing x from the fifteen sites.
def score (S : Config K) (xs U : List V) (x : V) :=
  33 + blockedCount S xs U + centered S xs U x - wt (blocked S xs U x)

theorem faceScore (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (len : xs.length=18) (u : U.Nodup) (sz : U.length=4) (s : U ⊆ xs)
    (v : [a,b,c,x].Nodup) (e : ∀ i, i ∈ U ↔ i ∈ [a,b,c,x]) :
    tot (outside xs U) (fun y => tot (outside xs U) (visible S a b c y)) =
      2 * score S xs U x := by
  let T := outside xs [a,b,c]
  let R := outside xs U
  let F := visible S a b c
  have nd : T.Nodup := n.filter _
  have mx : x ∈ T := outMem.mpr ⟨s ((e x).mpr (by simp)),by simp at v ⊢; grind⟩
  have p : (T.erase x).Perm R := by
    apply (List.perm_ext_iff_of_nodup (nd.erase x) (show R.Nodup from n.filter _)).mpr
    intro y
    rw [nd.mem_erase_iff]
    unfold T R
    rw [outMem,outMem,e]; simp; grind
  have split (G : V → Int) : tot T G = G x + tot R G := by
    rw [eraseTot _ _ mx, Config.permSum _ _ _ p]
  have sub : [a,b,c] ⊆ xs := by intro i mi; exact s ((e i).mpr (by grind))
  have t : [a,b,c].Nodup := by simp at v ⊢; grind
  have all : tot T (fun y => tot T (F y)) = 2*42 := fortyTwo S bad n ind len t sub
  have d : tot T (F x) + blockedCount S xs U + centered S xs U x =
      9 + wt (blocked S xs U x) := degreeEq S bad n ind len u sz s v e
  have z : F x x=0 := diagonal S ind v sub
  have rest : tot R (fun y => tot T (F y)) =
      tot R (F x) + tot R (fun y => tot R (F y)) := by
    rw [← addTotals]
    apply Fan.equalSum
    intro y _
    rw [split,show F y x=F x y from symmVisible S]
  rw [split,rest,split (F x),z] at all
  rw [split,z] at d
  change tot R (fun y => tot R (F y)) = 2 * score S xs U x
  unfold score
  omega

theorem total364 (bad : S.Counter) (n : xs.Nodup) (ind : Independent S xs)
    (len : xs.length=18) (u : U.Nodup) (sz : U.length=4) (s : U ⊆ xs) :
    tot U (score S xs U) = 144 + 2 * blockedCount S xs U := by
  have e : tot U (score S xs U) + blockedCount S xs U =
      tot U (fun x => 33 + blockedCount S xs U + centered S xs U x) := by
    conv => lhs; rhs; unfold blockedCount; rw [numTot]
    rw [← addTotals]
    apply Fan.equalSum
    intro x _
    unfold score wt
    omega
  rw [addTotals,fixedTot,sz] at e
  have h := splitFive S bad n ind len u sz s
  have k := exactExtensions S bad n ind len u sz s
  omega
#print axioms crossCap
#print axioms fortyTwo
#print axioms degreeEq
#print axioms faceScore
#print axioms total364
end Cross
end
end Sites827.Rect
