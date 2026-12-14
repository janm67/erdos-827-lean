# Counting circumcenters on full sites

**Theorem.** For 37 distinct planar sites with no three collinear and no four concyclic, fix any positive circumradius. A site is full if each of its 36 incident sides has two distinct triangle completions at that radius. There are **at most 32 full sites**.

This settles the remaining cases 5, 6 and 7 from [AnchorEight](AnchorEight.md) simultaneously. It also excludes a core of size 33. In the 663-repeated-side case where the three remaining sides are single, the single sides form a triangle by [Config.pattern](RadiusCross.lean). The other 34 sites would be full. The theorem leaves open the separate 663 case where the three missing sides have zero completions and touch at least five sites.

Combining this theorem with the Lean counting argument below gives **S ≥ 5,221** for any counterexample to the rainbow five statement. Here S counts unordered side and radius combinations with two completions. The geometric proof is partially formalized. The global deduction from the two excluded patterns is checked in Lean.

## A core of 33

Suppose there are 33 full sites. Choose 33 as the core even if there are more. Call the other four external. Scale the chosen radius to √3/2. Every triangle mentioned below has this circumradius.

Draw circles of that radius around the sites. For a side with a full endpoint the two completions have different circumcenters, since four sites cannot be concyclic. These centers are exactly the two transverse intersections of the corresponding site circles. In particular every distance from a core site to another site is strictly less than √3. Each crossing on a core circle is a triple point, with no fourth circle through it.

Color each core site by the parity of the number of other open disks containing a regular point on its circle. The color is well defined since each crossing toggles two memberships. At a triple point the circles not through it contribute a common offset. For the circle of i the local parity is odd if the radial line through i separates the two other sites. Indeed a small step along the circle enters exactly those of the two disks whose center vectors from the triple point have positive dot product with the tangent direction.

For acute triangles the three gaps between consecutive radius directions are all less than π, so every radial line separates the other two vertices. For obtuse triangles one gap exceeds π and only the middle direction on the remaining arc separates the others. That direction corresponds to the obtuse vertex. Right triangles in the core are impossible by the strict distance bound. Thus monochromatic core triangles are acute and mixed core triangles are obtuse with the exceptional color at the obtuse vertex.

## Choosing the origin

Use the center of the smallest enclosing disk of the core as origin and write ρ for its radius. Its center lies in the convex hull of its contact sites, since a small move toward that hull would otherwise shrink the disk. Triangulating the hull gives either a supporting diameter or three contacts surrounding the center. In the latter case the largest central gap is between 120 and 180 degrees, so one chord has length at least √3ρ. Hence ρ ≤ 1.

For every external site x, averaging its squared distances to the supporting contacts with convex weights giving the origin yields

$$\|x\|^2+\rho^2\le3.$$

For an acute core triangle with circumcenter o, average the squared norms of its three vertices with convex weights giving o. The result is

$$\|o\|^2+3/4\le\rho^2\le1.$$

These identities use only expansion of squared distances.

## No color contains 24 sites

If a color has at least 24 sites, choose exactly 24 of them as a set U. Let V consist of the remaining 13 sites, including the four external ones. Write P,R,L for the counts of triangles containing respectively three, two or one site of U. Counting sides within U and sides across the cut gives

$$3P+R=24\cdot23=552,\qquad R+L=24\cdot13=312.$$

Every side in V has at most two completions, so L ≤ 13·12 = 156. Consequently 156 ≤ R ≤ 312 and **80 ≤ P ≤ 132**. Since these P triangles are acute, at least one exists and ρ² ≥ 3/4. The external norm bound now gives ‖x‖ ≤ 3/2 for each external site.

For each side with a full endpoint sum the two squared circumcenter norms. Let I be the sum of these quantities on sides within U and J half their sum on sides across the cut.

A triangle with two sites in U contributes once to I and twice with factor 1/2 to J. Its contributions cancel. A triangle with just one site in U contributes nonpositively to I−J. Each triangle inside U contributes at most 3/4 because its center has squared norm at most 1/4. Thus

$$ I-J\le 3P/4\le99. $$

On the other hand, the two centers o,o' on a side pq are reflections in its midpoint, so o'=p+q−o. Expanding with ‖o−p‖²=‖o−q‖²=3/4 gives

$$ \|o\|^2+\|o'\|^2=3/2+2p\cdot q.$$

Put Sᵤ=∑ᵤp, Sᵥ=∑ᵥp and Wᵤ=∑ᵤ‖p‖². Then Wᵤ ≤ 24 and ‖Sᵥ‖ ≤ 9+4·(3/2)=15. Summing the identity gives

$$
\begin{aligned}
 I-J &= \tfrac34(24\cdot23-24\cdot13)
 +\|S_U\|^2-S_U\cdot S_V-W_U\\
 &\ge 180-\tfrac14\|S_V\|^2-W_U\\
 &\ge 180-225/4-24=399/4.
\end{aligned}
$$

This exceeds 99. Thus both classes have at most 23 sites.

## The smaller color cannot have ten or more sites

Write a ≤ b for the two class sizes. We now have a+b=33 and a ≥ 10. Let tᵢ be a core site's squared norm, E the sum of tᵢ on the smaller class, and D the sum of 1−tᵢ on the larger class.

Write A,M for the counts of monochromatic and mixed core triangles. Write B for the count with exactly two core sites and C for those among B on an opposite-color core side. Counting core sides, opposite-color sides and core-to-external sides gives

$$3(A+M)+B=33\cdot32,\qquad 2M+C=2ab,\qquad B\le132.$$

Give the two colors signs +1 and −1, with +1 on the larger class. Sum squared core distances with the product of the endpoint signs to get W. Expansion gives

$$ W=(b-a)(b-D-E)-\left\|\sum_i s_i p_i\right\|^2.$$

Every acute triangle has sum of squared side lengths greater than 6 by the sine rule and the identity ∑sin²α=2+2cosα cosβ cosγ. Every mixed triangle contributes positively by the cosine rule. Each opposite-color boundary contribution exceeds −3. There are core triangles, and every core side is used twice, so 6A < 2W+3C. Eliminating the counts yields

$$ (b-a)(E+D)<33+B-a^2\le165-a^2\le5(b-a), $$

where the last step uses a(a−10) ≥ 0. Thus **E+D < 5**.

Choose a site in the smaller class with minimum t=s, so 0 ≤ s < 1/2. Pair the other two vertices of every triangle through it. Each neighbor occurs exactly twice. Use weights s+t−1 on the other smaller-class sites, 1−t on the larger class, and 1−2s on each external site. Every pair has nonnegative weight.

* Two smaller-class neighbors with squared norms x,y give an acute triangle. Its squared sides sum to more than 6 and to at most 3(s+x+y), so 2s+x+y−2 ≥ 0.
* A smaller-class neighbor p and larger-class neighbor j give an obtuse angle at j. Writing i for the chosen site, s+tₚ−tⱼ equals ‖i+p−j‖²−2(i−j)·(p−j), which is positive.
* A smaller-class neighbor with squared norm x and an external site give x−s ≥ 0. All other pairs consist of two nonnegative weights.

Summing and dividing by two yields

$$0\le (a-1)(s-1)+E-s+D+4(1-2s)=E+D-5-(a-10)(1-s)<0.$$

This contradiction proves the theorem.

## Global collision threshold

[**BeyondPeak.lean**](BeyondPeak.lean) works in the labeled model of [RadiusCross.lean](RadiusCross.lean). The input `Config.avoidPeaks` rules out a radius repeated on every side and a radius repeated everywhere except for three single sides forming a triangle. These would give 37 and 34 full sites, respectively. The proof above supplies this input in the real Euclidean plane.

Here is the arithmetic behind `Config.beyondPeak`. Suppose a counterexample has S ≤ 5,220. For each radius let q be twice the number of repeated sides and z the existing quantity `Config.net`. The refined per-radius estimates in `rowSharp` give z ≥ 0 for q < 468, z ≥ 1,800 for 468 ≤ q < 900 and z ≥ 176 for q ≥ 900. With the earlier global inequalities, `rangeSharp` forces exactly eight radii with q ≥ 468, all eight with q ≥ 900, and total Z=∑z ≤ 2,226.

For those eight radii let d=1,332−q. Their deficits sum to at least 8·1,332−2·5,220=216. None can have d > 184, since that costs at least 1,170 plus 7·176 for the others. The sharpened estimates give

$$2z\ge11d+220,\qquad z\ge7d+92\quad\text{or}\quad2z\ge11d+538.$$

If all eight satisfy the first alternative, Z ≥ 7·216+8·92=2,248. Otherwise 2Z ≥ 11·216+7·220+538=4,454. Thus even the latter case gives **Z ≥ 2,227**, a contradiction.

Consequently S ≥ 5,221. The [ordered deficit](GlobalBudget.md) is at most 12,202 in a counterexample. An upper bound S ≤ 5,220, equivalently an ordered deficit of at least 12,204 by evenness, would suffice to prove the rainbow statement. This upper bound remains open.

## Verification

[Centers.lean](Centers.lean) checks the pair identity, weighted distance algebra, the contradictory bounds on I−J from the displayed count and moment hypotheses, and the final link argument using [AnchorEight.lean](AnchorEight.lean). The disk construction, parity coloring, geometric incidence identities and passage to `Config.avoidPeaks` remain written. [BeyondPeak.lean](BeyondPeak.lean) checks the global reduction from that explicit hypothesis, including the deficit conversion in the repository's model. There is no claim of an end-to-end formalization of the geometric theorem.

From the repository root with Lean 4.33.1 and Std, run

```sh
export LEAN_PATH=.
lean -o AnchorEight.olean AnchorEight.lean
lean Centers.lean
lean -o RadiusCross.olean RadiusCross.lean
lean -o GlobalBudget.olean GlobalBudget.lean
lean BeyondPeak.lean
```
