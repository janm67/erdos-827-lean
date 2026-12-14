# Parity with missing sides

Fix one circumradius, scaled to one, on 37 distinct planar sites with no three collinear and no four concyclic. Call a site full when each of its 36 incident sides has two distinct completions at that radius.

**Result.** In any choice of 34 full sites, the parity classes have sizes a and 34−a where **5 ≤ a ≤ 10** for the smaller class. In particular this applies when 663 sides repeat and the three single sides form a triangle, the case of `Config.pattern` in [RadiusCross.lean](RadiusCross.lean). It allows arbitrary behavior among the three excluded sites. Three missing sides need not in general be supported on three sites.

This is a written proof with [Lean checks of the scalar steps](ParityDefect.lean). It does not exclude the whole 663 case or raise the global collision threshold.

## Keeping only full sites

Take a core of n full sites. For every core site i the unit circle about i crosses each other site circle twice, transversely, at triple points. Indeed the two completions have different circumcenters by general position, and each intersection has exactly one further site circle through it. In particular the distance from any core site to any other site is less than two.

Use the [parity coloring](GlobalBudget.md) on core sites alone. The count of other open disks at a regular point of a core circle changes by an even number at each crossing. At a core triangle's circumcenter the local parity on each circle, up to a common offset, records whether its radius line separates the other two vertices. Thus all core triangles of unit circumradius are either acute monochromatic or obtuse mixed with the exceptional color at the obtuse vertex. No color is needed outside the core.

Charge every acute core triangle across one shortest side to its other completion. This side has length at most √3. As in the previous height argument, two acute completions would lie more than two units apart. One of them is a core site, so this is impossible even if the other is external. A mixed core recipient has just one same-color side. A recipient with an external site has just one core side. Each charge therefore has a distinct recipient.

In one class of size s, let P count triangles entirely in that class and R triangles with exactly two sites there. Then

$$s(s-1)=3P+R,\qquad P\le R,\qquad R\le s(37-s).$$

For the last inequality each external vertex has s incident sides to the class, each used twice, and each such triangle consumes two uses. Hence s−1 ≤ 4(37−s) for positive s, giving **s ≤ 29**. For n=34 this forces a ≥ 5.

## Counting the boundary

Write a ≤ b for the class sizes. Let A and M count acute and mixed core triangles, B triangles with exactly two core sites, and C the number among B whose core side has different colors. Counting core sides and cross-color sides with multiplicity gives

$$3(A+M)+B=n(n-1),\qquad 2M+C=2ab,\qquad B\le n(37-n).$$

Charging also gives A ≤ M+B−C. Let W be the sum over unordered core pairs of squared distance with positive sign for same-color pairs and negative otherwise. Summing over triangles counts each core pair twice. Each acute core triangle contributes more than 8, each mixed core triangle a positive amount, and a boundary triangle contributes at least zero or at least −4 according to its core side. Thus

$$2W\ge 8A-4C,\qquad 3W\ge 4[n(n-1)-B-3ab].$$

The unknown C cancels. As in the universal case, use within-class sums of squared distances to the respective centroids, denoted by Va and Vb, and squared centroid separation g. For two nonempty classes,

$$W=(b-a)(V_b-V_a)-abg,\qquad 3V_b\le4b.$$

Combining gives **a² ≤ n+B ≤ n(38−n)**. For 34 full sites this gives a ≤ 11.

## Why 11 is impossible

Suppose a=11, b=23. Center coordinates at the majority centroid. Put V=Vb and D=Va+11g, the sum of squared norms in the minority. Since B ≤ 102, we have 3W ≥ 4(1122−102−759)=1044. Therefore

$$348\le W=12(V-V_a)-253g\le12(V-D),\qquad 29+D\le V\le92/3.$$

Let P count minority-only triangles and L mixed core triangles with two minority vertices. Boundary triangles on a minority pair number at most 33. Counting minority sides and their squared lengths gives

$$3P+L\ge110-33=77,\qquad 8P\le2\cdot11 V_a\le22D.$$

For a majority site j let tⱼ be its squared norm and wⱼ the number of these L triangles at j. Then ∑wⱼ=L and wⱼ ≤ 11 by counting incident minority sides. Put U=∑wⱼtⱼ. For each such triangle with minority vertices p,q, obtuseness at j implies

$$\|p\|^2+\|q\|^2-\|j\|^2=\|p+q-j\|^2-2(p-j)\cdot(q-j)>0.$$

Each minority site occurs at most 20 times by counting its ten minority sides twice. Using the weaker 22 gives U ≤ 22D.

Set Q=∑tⱼ² and F=∑(tⱼ−1.3)². The [fourth-moment calculation](GlobalBudget.md) before applying Cauchy gives 23Q+2V² ≤ 92V. Consequently

$$2300F\le3220V-200V^2+89401\le14581-8380D.$$

The second step uses (V−29)² ≥ 0 and V ≥ 29+D. For each site, 0.8 ≤ t + (t−1.3)²/2 by completing the square. Multiply by w and sum, using w ≤ 11 on the square, to get

$$616-66D\le8L\le10U+55F\le220D+55(14581-8380D)/2300.$$

This is impossible for 0 ≤ D ≤ 5/3. Hence a ≤ 10.

## Scope of verification

Lean checks the scalar inequalities, including the weighted fourth-moment contradiction. The coloring, charging, incidence counts, derivation of the fourth moment from planar coordinates, and assembly into a theorem about configurations remain written. The theorem `survivors` gives integer witnesses for each size 5 through 10 in the explicitly defined coarse counting relaxation with B=102 and C=0. These witnesses establish neither a triangle design nor geometric realizability.

With Lean 4.33.1 and Std, from the repository root run

```sh
lean -o RadiusCross.olean RadiusCross.lean
LEAN_PATH=. lean -o GlobalBudget.olean GlobalBudget.lean
LEAN_PATH=. lean ParityDefect.lean
```
