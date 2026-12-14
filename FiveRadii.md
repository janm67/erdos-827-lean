# Five radii must share at least seven full sites

Consider 37 planar sites with no three collinear and no four concyclic. A **collision** is an unordered side and a radius for which two triangles on that side have the given circumradius. Let S count collisions. A site is **full** at a radius if all 36 incident sides have two completions at that radius.

**Theorem.** Suppose no five sites have ten distinct circumradii and S ≤ 5,221. Then there are five distinct radii, each with 31 full sites, 660 double sides and six single sides. At least seven sites are full at all five radii simultaneously.

This strengthens the one-radius conclusion of [CoreMoments](CoreMoments.md). The global deduction in [FiveRadii.lean](FiveRadii.lean) assumes the bound of 31 full sites at every radius. That geometric bound has a written proof with separately checked arithmetic. The previous lower bound S ≥ 5,221 stands. A contradiction to the new simultaneous condition would raise it to 5,222.

## What the six external sites can do

Fix one of these radii. Every side has at least one completion. At each site, counting the two incident sides of each triangle shows that the number of single sides is even. The six nonfull sites therefore have two single sides each, giving a six-cycle or two disjoint triangles. Call the other 31 sites the core.

Let k count triangles entirely on the six external sites at this radius. Let t count triangles on two external sites and one core site. The 15 external pairs have 6 + 2·9 = 24 uses, so **3k + t = 24**.

| Graph of the single sides | Maximum k from the external pairs | Minimum t | Equality condition |
|---|---:|---:|---|
| Two disjoint triangles | 6 | 6 | Each external triangle uses exactly one single side |
| Six-cycle | 8 | 0 | Three pairs of opposite points about a common midpoint |

With two disjoint triangles every triple contains a single side by the pigeonhole principle. There are only six such sides. Equality uses all of them once, with none left for a core completion.

For the cycle label the sites 0 through 5 in cyclic order in the graph, independently of their planar order. At k = 8 all 24 uses are taken. Only 024 and 135 avoid single sides. Both must occur, and the other six triangles each use exactly one single side.

For edge i,i+1 the third vertex must be i+3 or i+4, with all indices modulo 6. Let the two indicators be uᵢ,vᵢ, so uᵢ+vᵢ=1. The chord i,i+2 already occurs in an alternating triple, hence uᵢ₋₁+vᵢ₊₂=1 and uᵢ=uᵢ₊₃. The chord i,i+3 requires uᵢ+uᵢ₊₃+vᵢ₋₁+vᵢ₊₂=2. Consequently uᵢ=uᵢ₋₁. Reversing the cycle exchanges the two possibilities. The unique pattern up to relabeling is

$$013,\ 024,\ 025,\ 034,\ 124,\ 135,\ 145,\ 235.$$

Write a through h for the centers in that order and xᵢ for the sites. Two distinct triangles of the same radius sharing a side have different centers by general position. The centers sum to the sum of the endpoints, by reflection in the midpoint. For instance b+c=x₀+x₂. Subtract the endpoint sum from the center sum for each double side ij and call the resulting zero vector Lᵢⱼ. Then

$$
\begin{aligned}
x_0+x_3-x_1-x_4&=-L_{02}-L_{03}+L_{04}+L_{13}+L_{25}-L_{35},\\
x_1+x_4-x_2-x_5&=L_{03}-L_{04}-L_{13}-L_{14}+L_{15}+L_{24}.
\end{aligned}
$$

This proves central symmetry. [SixSites.lean](SixSites.lean) checks the count inequalities, the choice of orientation, and the coordinate implication from the nine reflection equations.

## Both local bounds are sharp

[SixSites.py](SixSites.py) verifies both examples using exact polynomial arithmetic. The examples concern the external pairs. They leave the full-site conditions on the rest of the configuration open.

**Two triangles.** Use radius 65 and the sites in the following order.

$$
(0,0),\ (-41,-3),\ (11,23),\ (47,-79),\ (74,-58),\ (58,-56).
$$

Exactly 013, 023, 124, 134, 235, 245 have this radius. The single sides are the edges within 012 and within 345. The pairs 04, 05 and 15 each need two completions outside the six sites. All other cross pairs already have two.

These six missing uses can be filled if only the 15 external pair counts and general position are required. The three pairs are shorter than the diameter. On each of the two radius-65 circles through each such pair choose a fresh point. No other external site lies on any of those six circles, since that would already give a completion. The circles are distinct for the same reason. At each step avoid the other prescribed circles, all other fixed-radius circles on external pairs, and the lines and circumcircles determined by previously chosen sites, including the original six. Only finitely many points of the current circle are forbidden. This preserves general position and creates precisely the desired external pair counts. Further sites can be added off the same finite families of curves.

**Cycle.** Take squared radius 3. Let x be a root of

$$3x^6-39x^5-170x^4+575x^3+370x^2-828x+81=0$$

between 103340/10⁶ and 103341/10⁶. The endpoint signs are opposite. Use the polynomials a,b in the function `cycle` of the checker and c=x. Take three planar vectors P,Q,R with Gram matrix

$$\frac12\begin{pmatrix}2a&1-a&1-c\\1-a&2b&1-b\\1-c&1-b&2c\end{pmatrix}.$$

The first two leading principal minors are positive and the determinant vanishes. The Schur complement of the leading two by two block is therefore zero, giving a positive semidefinite matrix of rank two. The six sites P,−Q,R,−P,Q,−R have precisely the eight listed triangles and exhaust every external pair requirement.

**Verification.** For squared side lengths p,q,r the checker computes 16 times the squared area as 4pq−(p+q−r)². Nonzero area excludes collinearity and the circumradius squared equals pqr divided by this quantity. Each of the 15 four-site squared-distance matrices has nonzero determinant, excluding cyclicity. Indeed for four points on a circle centered at the origin the squared-distance matrix is a constant matrix minus twice a rank-at-most-two Gram matrix. All 15 pair distances are positive and below the diameter. Polynomial equalities are checked by reduction modulo the sextic, nonvanishing by coprimality, and positivity by rational lower bounds on the root interval. The test needs no floating-point tolerance.

## Why five radii are necessary

Use the notation of [Peak31.lean](Peak31.lean). For each radius let q be twice the number of double sides, d=1,332−q, and z the net cost `Config.net`. Write e=1 if the radius has 31 full sites, 660 double sides and six single sides, and e=0 otherwise. The total E of these indicators counts distinct radii because the palette has no duplicates.

The per-radius bounds proved in `rowFive` are z ≥ 0 for q < 468, z ≥ 1,800 for 468 ≤ q < 900 and z ≥ 180 for q ≥ 900. With the earlier global inequalities, `rangeFive` forces exactly eight radii with q ≥ 468, all eight with q ≥ 900, and total cost Z ≤ 2,401. Their total deficit D is at least 8·1,332−2·5,221 = 214. A deficit above 184 in one of the eight would cost at least 1,170, giving Z ≥ 1,170+7·180 = 2,430.

The sharper estimates for the eight radii are

$$4z\ge19d+690-198e,$$

$$z\ge8d+89-5e\qquad\text{or}\qquad 4z\ge19d+1502.$$

Two details explain the improvement over the single-radius argument.

* **Small deficits.** At d ≤ 60, let k be the number of nonfull sites and T the sum of `Config.excess` at this radius. The existing budget gives z ≥ T−d. For a site incident to j nondouble sides, its excess is at least j(34−j)/2, and at least 70 when j=1. For m equal to 9 or 11, if at least 4+2m sites are full, then j ≤ 32−2m. The chord of this quadratic between 2 and 32−2m gives T ≥ md+(32−2m)k, with j=1 covered separately. The bound T ≥ 110k−40d follows for at least 22 full sites. The proof of `smallFive` combines these with the earlier estimates, separating d=12,14,16 and using that the sum of all link sizes is three times the number of triangles.
* **Larger deficits.** In the graph of nondouble sides let h count vertices of degree at least 14, let x,y be the degree sums on the high and low groups, and let c count edges between them. For a high vertex of degree j the contribution to twice the net cost is at least 11(36−j). This follows from the local loss and request inequalities, splitting at 36−j=17. Thus the flow argument of [BeyondPeak](BeyondPeak.lean) gives both 2z ≥ 396h−11x+19y and 2z ≥ 396h−11x+(19−h)y+13c. For h=1 the last two terms can be replaced by 17y+26c. Since x ≤ h(h−1)+c, c ≤ y and 14h ≤ x ≤ 36h, checking h from 0 to 13 gives 2z ≥ 19d or 4z ≥ 19d+1502 for d=x+y ≤ 184. When d > 60 this supplies the required estimates.

Now suppose E ≤ 4. If the first alternative holds at all eight radii, then

$$Z\ge 8D+8\cdot89-5E\ge 2404.$$

Otherwise at one radius the second alternative adds at least 812 to its baseline bound on 4z. Summing gives

$$4Z\ge19D+8\cdot690-198E+812\ge9606>9604.$$

Both contradict Z ≤ 2,401. Hence E ≥ 5. Choose five such radii. Each misses only six sites from its full set. Their common full set has size at least 37−5·6=7. The Lean theorem `Config.sevenCommon` includes the choice of five distinct palette entries and the common-site count.

## A simultaneous geometric test

Choose one common full site p and translate it to the complex origin. Let w run through the other 36 nonzero site vectors. Define

$$P_p(z,t)=\prod_w (z^2-twz+w/\overline w).$$

At t=1/R the two roots for w are the unit directions z of the centers Rz of the two radius-R circles through p and w. Fullness makes every such center occur twice, since it lies on exactly two other site circles. Consequently P is a monic square in z at all five reciprocal radii, for every one of the seven common sites.

This gives a concrete test across sites. Match the coefficients of z⁷² through z³⁶ to the square of a monic degree-36 polynomial in z, solving successively for its coefficients in t. Every remaining coefficient of the difference must vanish at all five values of t. It also vanishes at their negatives since P(−z,−t)=P(z,t). The same degree-ten factor must therefore divide all these residual polynomials at all seven sites. They cannot all be identically zero at a site, since at t=0 no two factors share a root by noncollinearity. Whether this common factor is possible remains open here.

## Reproducing the checks

Use Lean 4.33.1 with Std and Python 3 with SymPy (tested with 1.14.0). Run from the repository root.

```sh
export LEAN_PATH=.
lean -o RadiusCross.olean RadiusCross.lean
lean -o GlobalBudget.olean GlobalBudget.lean
lean -o BeyondPeak.olean BeyondPeak.lean
lean -o Peak31.olean Peak31.lean
lean FiveRadii.lean
lean SixSites.lean
python3 SixSites.py
```

The global reduction is checked in Lean from the full-site cap. The local Lean results take the incidence counts and center equations as hypotheses. The geometric interpretations, the extension argument and the simultaneous polynomial test are written proofs. The two examples are checked by the separate exact Python program. Whether either example extends to a configuration with 31 full sites is open here.
