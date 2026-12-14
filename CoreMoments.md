# A fixed radius has at most 31 full sites

Consider 37 distinct planar sites with no three collinear and no four concyclic. Fix a positive circumradius. A site is **full** if every one of its 36 incident sides has two distinct triangle completions at that radius. A side with exactly one completion is **single**.

**Results.** At most 31 sites are full. If there are 31, the smaller parity class has size 9 through 13. At the global lower bound of 5,221 collisions, a counterexample requires a radius with exactly 31 full sites, 660 repeated sides and six single sides. The single sides form a six-cycle or two disjoint triangles. Neither configuration is asserted to be realizable.

This also narrows the separate case of 663 repeated sides. Three singles would form a triangle by parity, leaving 34 full sites, which is impossible. The other possibility is three sides with no completions. Their endpoints must cover six sites by the new bound, so they form a matching. To see the dichotomy, each site's number of single sides is even since each incident triangle uses two sides there.

## Setup

Suppose we can select n full sites, with n equal to 32 or 31, and put e=37−n. Call the selected sites the core. Scale the chosen circumradius to √3/2. Every triangle counted below has this radius. Use the parity coloring and smallest enclosing disk of the core from [the circumcenter argument](Centers.md). Briefly, on a core site circle every intersection is a transverse triple point. The parity of coverage by other open disks therefore defines a color. At a triple point, up to a common offset, the color is odd when a radial line separates the other two vertices. Thus a monochromatic core triangle is acute. A mixed one is obtuse at the exceptional color. For two core vertices of different colors and an external third vertex, the obtuse vertex must be one of the core vertices. All three pairwise distances in this last triangle are less than √3 by fullness of the two core vertices.

Let a ≤ b be the core class sizes. Write A,M for the counts of monochromatic and mixed core triangles. Write B for the count on two core vertices and C for those among B on a cross-color core side. Let T count triangles on one core vertex. Pair incidences give

$$
3(A+M)+B=n(n-1),\quad 2M+C=2ab,\quad B+T=ne.
$$

Put L=n(n−1−e)−3ab. Then 3A=L+T+3C/2. Also T ≤ e(e−1) and C ≤ 2ae. For both n, L is positive even at the most balanced split, so there is an acute core triangle.

Take the disk center as origin and let **r be the squared disk radius**. As in [Centers.md](Centers.md), 3/4 ≤ r ≤ 1 and every acute core triangle has squared circumcenter norm at most r−3/4. The following refinement for an external site x is useful.

$$\|x\|^2\le6-5r.$$

For r>3/4 the disk has three supporting contacts surrounding its center. The largest angular gap between consecutive contacts is at most twice arcsin(√3/(2√r)), since all contact distances are less than √3. Thus there is a contact in the direction opposite x to within half this gap. Its scalar product with x is at most −‖x‖√(r−3/4). At r=3/4 a nonpositive scalar product suffices and follows from the convex hull property. Using the distance from that contact to x gives

$$\|x\|^2+r+2\|x\|\sqrt{r-3/4}\le3.$$

Hence ‖x‖ ≤ 3/2−u for u=√(r−3/4) in [0,1/2]. Squaring gives the refinement since 6u² ≤ 3u.

## Small minority classes

Sum squared circumcenter norms over pair occurrences. Give same-color core pairs coefficient 1, cross-color core pairs and core-to-external pairs coefficient −1/2, and external pairs coefficient zero. Call the sum J.

Each mixed core triangle and each boundary triangle on a same-color side contributes zero. Other triangles outside the core contribute nonpositively. Thus J ≤ 3A(r−3/4). Conversely, the two centers on each pair pq having a full endpoint give a sum of squared norms equal to 3/2+2p·q. Writing X,Y,Z for the vector sums in the two core colors and the external set, the quadratic term in J, apart from subtracting the core squared norms, is

$$\|X\|^2+\|Y\|^2-X\cdot Y-Z\cdot(X+Y)\ge-\|Z\|^2.$$

This follows by completing squares, or summing the three squared pairwise differences of X,Y,Z and dividing by two. With h=4J we get

$$3L-4nr-4e^2(6-5r)\le h\le(4r-3)(L+e(e-1)+3ae).$$

For n=32 and a ≤ 9, or n=31 and a ≤ 7, the difference between the lower and upper bounds is minimized at r=1 and at the largest a in that range. The respective differences are 39 and 56, excluding these cases. [CoreRanges.lean](CoreRanges.lean) checks both inequalities are incompatible.

## Large minority classes

Write E for the sum of minority squared norms and D for the sum of majority deficits 1−‖p‖². The signed squared-distance estimate of [Centers.md](Centers.md) gives

$$(b-a)(E+D)<n+B-a^2\le n(e+1)-a^2.$$

Indeed if W is the sum with sign positive for matching colors and negative otherwise, then 6A < 2W+3C and W ≤ (b−a)(b−D−E). For a ≥ 2e+2 we deduce E+D < e+1, since a² ≥ 2a(e+1). The balanced case already contradicts strictness.

Choose a minority site with minimum squared norm s. Then as ≤ E implies 2s < 1. The [local pairing argument](AnchorEight.md) assigns weights s+t−1 to minority neighbors of squared norm t, 1−t to majority neighbors, and 1−2s to each external neighbor. Every pair through the chosen site has nonnegative weight and every neighbor occurs twice. Therefore

$$0\le E+D-(a-1-e)+(a-2-2e)s\le E+D-(e+1)<0.$$

This excludes a ≥ 12 for n=32 and a ≥ 14 for n=31.

## The remaining linear certificates

For 32 core sites only 10–22 and 11–21 remain at this stage. We exclude both, and for 31 sites we also exclude 8–23. The following table specifies the partitions of r in thousandths. Each adjacent pair gives a closed interval.

| n | a | Endpoints multiplied by 1,000 |
|---|---|---|
| 32 | 10 | 750, 825, 1000 |
| 32 | 11 | 750, 825, 940, 980, 995, 1000 |
| 31 | 8 | 750, 910, 1000 |

For an interval [l,h], bound core squared norms by h and external squared norms by 6−5l. Use groups a,b,e, ordered as written. The following describes the rows of [CoreMoments.py](CoreMoments.py). Each certificate combines only a subset of the rows.

* A single group letter denotes the sum of squared norms in that group. A name such as gab denotes the scalar product of two group vector sums. The diagonal is bounded by the group size times its squared-norm sum by Cauchy. Every squared norm of an integer linear combination of group sums is nonnegative.
* For every sorted triangle type t except eee, use its count, its sum of squared center norms (suffix o), its squared-norm sums over vertex occurrences (single-letter suffix), and its squared-distance sums over side occurrences (two-letter suffix). All are nonnegative. For example, aabab is the sum of both ab sides in every aab triangle. A vertex occurring in two such sides is counted twice when summing their endpoint norms.
* For pairs touching the core, sum counts, squared lengths, squared circumcenter norms and endpoint squared norms by group. Each pair occurs twice. The center row uses 3/2+2p·q. The distance row uses ‖p‖²+‖q‖²−2p·q. For ee impose only the upper count and distance bounds since each pair occurs at most twice. No external-only triangle is needed.
* Each squared side length d is at most 3 and at most twice the sum m of the squared endpoint norms. Let w be the squared norm of the circumcenter o. For each positive rational parameter k used by the checker, the two polar rows are

$$\pm(m-2w-3/2)\le k w+(3-d)/k.$$

Indeed m−2w−3/2=2o·(p+q−2o) and ‖p+q−2o‖²=3−d. Apply the squared-norm inequality and average over the occurrences of that side type in a triangle, then sum over triangles of that type. This averaging accounts for the multiplicities in the code.

* On aaa and bbb the squared center norm is at most h−3/4 and the sum of squared sides exceeds 6. On aab or abb the same-color squared side exceeds the sum of the others. On abe the squared ab side is bounded above by the sum of the two other squared sides by the opposite-color rule.

[CoreMoments.json](CoreMoments.json) supplies exact rational weights. All inequalities are written as linear forms ≤ 0. Equality rows can have either sign. In each of the nine cases the combination has every variable coefficient zero and constant coefficient one, a contradiction. The search used floating point to find a support, followed by exact rational solving and verification. Neither verification path requires a floating-point solver.

## The 5,221 endpoint

[Peak31.lean](Peak31.lean) proves `Config.endpoint5221` under the explicit bound of at most 31 full sites per radius. S counts unordered side and radius combinations with two completions. By [BeyondPeak](BeyondPeak.lean), the global lower bound on S in a counterexample is 5,221. Suppose S ≤ 5,221 and no radius has 31 full sites, 660 repeated sides and six singles simultaneously.

In the notation of [Centers.md](Centers.md), the revised per-radius lower costs z are 0, 1,800 and 203 in the three ranges of q. The global inequalities force eight large radii and total cost Z ≤ 2,401. Their deficits d=1,332−q sum to at least 214. A deficit above 184 would give Z ≥ 1,170+7·203, too large. For the other deficits the sharpened estimates give

$$2z\ge11d+274,\qquad z\ge7d+114\quad\text{or}\quad2z\ge11d+538.$$

If every large radius satisfies the first alternative, Z ≥ 7·214+8·114=2,410. Otherwise 2Z ≥ 11·214+7·274+538=4,810. Both contradict the cap. This proves the claimed necessity, without raising the lower bound on S.

At such a radius all six non-repeated sides are single. They touch exactly six sites and have even degree at each site. Thus every one of those six degrees is two. A simple 2-regular graph on six vertices is either one six-cycle or two triangles. These two alternatives, with the five remaining parity splits on 31 full sites, are the next cases to investigate.

## Reproduction and limits

Use Python 3.10 or later and Lean 4.33.1 with Std. Run from the repository root.

```sh
python3 -I -S CoreMoments.py
python3 MakeMomentLean.py
lean MomentChecks.lean
export LEAN_PATH=.
lean -o AnchorEight.olean AnchorEight.lean
lean CoreRanges.lean
lean -o RadiusCross.olean RadiusCross.lean
lean -o GlobalBudget.olean GlobalBudget.lean
lean -o BeyondPeak.olean BeyondPeak.lean
lean Peak31.lean
```

[MakeMomentLean.py](MakeMomentLean.py) clears denominators and generates [MomentChecks.lean](MomentChecks.lean). Lean checks each contradiction from the displayed linear hypotheses by adding positive multiples, with equality signs reversed where needed. [CoreRanges.lean](CoreRanges.lean) checks the scalar estimates including the small and large splits and the polar inequalities. The Euclidean construction, interpretation of the moment rows, selection of cases, and assembly into the full-site cap remain written proofs. The two verifiers share the same row definitions. The global Lean deduction starts from the cap as a hypothesis. The full rainbow five problem is open in this development.
