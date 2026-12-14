# The global deficit and the universal radius

For 37 distinct planar sites with no three collinear and no four concyclic, let S count pairs (unordered side, radius) for which two different triangles on that side have that circumradius. We show **a counterexample to the rainbow five statement must have S ≥ 5,219**. The argument combines the existing Lean reduction with a written elementary proof of the geometric endpoint. The earlier conditional route via Pinchasi gives the same number.

## Comparing the two counts

In [Left to Solve PR 294737](https://github.com/lefttosolve2/open-math-agents/pull/294737), each unordered side contributes 34 minus the number of ordered pairs of distinct equal-radius triangles on it. For fixed side and radius, there are at most two circumcenters, and each can carry at most one third site by general position. The centers are reflections across the side. The third sites need not be reflections. Hence the 35 choices of third site give at most 17 doubletons and at most 34 ordered pairs. Summing gives

$$ D = 34\binom{37}{2} - 2S = 22644-2S. $$

The H2 target of D ≥ 13,321 amounts to S ≤ 4,661. In any branch where we seek a contradiction it suffices to prove D ≥ 12,208, equivalently S ≤ 5,218, using the written argument below. Neither upper bound on S is proved here.

By `Config.necessaryPeak` and `Config.universalPeak` in [RadiusCross.lean](RadiusCross.lean), a counterexample has S ≥ 5,218 and at equality some one radius occurs twice on **every** side. This last property alone will be contradicted. We need no conic restriction for this step.

## A parity coloring

Scale the universal radius to one. Draw the unit circle about each site. Each pair of circles meets in two distinct points, the two circumcenters for that side. Thus all site distances are strictly less than two. All intersections are transverse, and each intersection belongs to exactly three circles. There are 444 unit-circumradius triangles since every side occurs twice. None is right.

Color each site by the parity of the number of other **open** unit disks covering a regular point on its circle. Passing any intersection toggles exactly two memberships, so this color is well defined.

Consider a triple intersection p. Disks other than the three involved give the same parity offset near p for all three circles. On the circle of site i, move a small distance from p in either tangent direction. Of the other two disks one enters precisely those whose vectors from p to their centers have positive dot product with that tangent. This follows by differentiating squared distance, with nonzero derivative by transversality. Thus the local contribution is odd exactly when the line through p and i separates the other two sites.

For an acute triangle all three successive central gaps are less than π by the inscribed angle theorem. Every vertex line separates the other two. For an obtuse triangle one gap exceeds π, so the three directions lie in an open semicircle. Only the middle direction separates the others, and its vertex subtends the major arc, giving the obtuse angle. Consequently acute triangles are monochromatic and obtuse triangles are mixed with the exceptional color at the obtuse vertex.

Write a ≤ b for the two class sizes, A for the acute count and M for the mixed count. Counting cross-color sides with multiplicity gives

$$ a+b=37,\qquad A+M=444,\qquad M=ab. $$

## A lower bound on the smaller class

Charge each acute triangle to the other triangle on a chosen shortest side. Its length is at most √3 by the sine rule. Put the endpoints at (±s,0), so the centers are (0,±h) with h²=1−s² ≥ 1/4. An acute completion lies on the same side as its center since the circumcenter is interior. Reflect coordinates if necessary to put it at (x,y) with y positive. Its projection lies strictly inside the base by acuteness at both endpoints. Hence

$$ y(y-2h)=s^2-x^2>0,\qquad y>2h\ge1. $$

Two acute completions would lie on opposite sides more than two units apart. Thus the recipient is mixed. Its unique same-color side determines the sender, so this charge is injective. Hence A ≤ M and ab ≥ 222. Since 7·30 = 210, we have a ≥ 8.

## An upper bound from signed squared distances

Give each same-color side weight equal to its squared length, and each cross-color side the negative of its squared length. Let W be the sum over unordered pairs. On mixed triangles the signed sum is positive by the cosine rule at the obtuse vertex. On acute triangles the sum exceeds 8. Indeed, for squared sides x,y,z, Heron's formula and the unit circumradius give

$$ 2(xy+yz+zx)-x^2-y^2-z^2=xyz, $$
$$ xyz(x+y+z-8)=(y+z-x)(x+z-y)(x+y-z)>0. $$

Every side occurs twice, giving W > 4A. Both classes are nonempty by the lower bound. Let each class have centroid μ and sum V of squared distances to its centroid, indexed by class. Expanding about the centroids, the two within-class sums are aVₐ and bVᵦ. The cross sum before negation is bVₐ+aVᵦ+ab‖μₐ−μᵦ‖². Therefore

$$ W=(b-a)(V_b-V_a)-ab\|\mu_a-\mu_b\|^2\le (b-a)V_b. $$

For completeness, write the b sites relative to their centroid as vectors uᵢ, put V=Vᵦ, Q=∑‖uᵢ‖⁴ and C=∑uᵢuᵢᵀ. The trace of C is V. Expanding over ordered pairs, the linear terms in the dot products cancel since ∑uᵢ=0. Thus

$$ 8bV \ge \sum_{i,j}\|u_i-u_j\|^4
=2bQ+2V^2+4\operatorname{tr}(C^2)\ge 6V^2. $$

The upper bound uses squared distances at most four and the ordered sum of squared distances 2bV. The lower bound uses bQ ≥ V² by Cauchy and twice the trace of C² minus V² equal to the sum of the squared difference of the diagonal entries and four times the squared off-diagonal entry. Hence 3V ≤ 4b, including V=0.

Combining gives 3A < b(b−a). Substituting A=444−ab yields 1,332 < 37²−a², or a² < 37. This contradicts a ≥ 8.

## Formal status

[GlobalBudget.lean](GlobalBudget.lean) works in the repository's labeled configuration model. Its palette uses squared radii, equivalent for positive real radii. It constructs ordered completions, proves the cap and deficit identity, gives a rainbow five for D ≥ 12,209, and forces a universal radius at D ≥ 12,208 under the counterexample hypothesis. `deficitImproved` proves S ≥ 5,219 and D ≤ 12,206 **assuming** every radius misses a side.

`acuteHeight`, `acuteEnergy`, `varianceBound` and `parityContradiction` check the corresponding scalar steps with explicit hypotheses. The geometric coloring, incidence and charging arguments, derivation of the moment and triangle hypotheses from coordinates, and their assembly into the missing-side theorem remain to formalize. There is also no translation here to the other project's Mathlib Finsets.
