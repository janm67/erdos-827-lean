# A local obstruction to a parity class of eight

**Result.** In any choice of 34 full sites, the smaller parity class has size **5, 6 or 7**. The argument below excludes 8, completing the reduction from [the external-site bounds](ExternalBudget.md). No condition on the three pairs among the external sites is needed.

Assume 37 planar sites with no three collinear and no four concyclic. Fix a circumradius, scaled to √3/2. Full means that every incident side has two distinct triangle completions at that radius. Take 34 full sites as the core and call the other three external. Use the [parity coloring](ParityDefect.md) and the enclosing unit disk from [ExternalBudget](ExternalBudget.md). All triangles counted below have the chosen radius.

## The upper bound

Suppose the classes have sizes 8 and 26. Let t be squared distance from the disk center. Write E for the sum of t over the eight minority sites and D for the sum of 1−t over the 26 majority sites. Both are nonnegative.

For clarity, let A and M count acute and mixed core triangles. Let B count triangles with exactly two core sites, C those among B with opposite colors on their core side. Counting sides twice gives

$$3(A+M)+B=34\cdot33,\qquad 2M+C=2\cdot8\cdot26,\qquad B\le102.$$

Let W sum squared core distances over unordered pairs with sign positive for matching colors and negative otherwise. An acute core triangle contributes more than 6 by the scaled acute-angle inequality, a mixed one contributes positively by obtuseness at the exceptional color, and a cross-color boundary triangle contributes at least −3. There are core triangles, so the inequality is strict. The signed centroid identity gives the other bound,

$$6A<2W+3C,\qquad W\le18(26-D-E).$$

Substitution gives **E+D < 4**. This uses only the coarser estimate on boundary triangles.

## One minority site suffices

Choose the minority site i with least t and put s=tᵢ. Then 8s ≤ E < 4. For every triangle through i, pair its other two vertices. Every other site occurs exactly twice in these pairs by fullness of i.

Assign the following weights to these other sites.

| Site | Weight |
|---|---|
| Minority with squared norm x | s+x−1 |
| Majority with squared norm y | 1−y |
| External | 1−2s |

**Each pair has nonnegative total weight.** Only a minority site can have negative weight, leaving three checks.

* For two minority sites with squared norms x,y, the triangle is acute. Its sum of squared sides exceeds 6 and equals three times the sum of squared norms minus the squared norm of the vector sum. Thus s+x+y > 2 and the pair contributes 2s+x+y−2 ≥ 0.
* For a minority p and majority j, the angle at j is obtuse. Hence tⱼ ≤ s+tₚ. Indeed the difference equals ‖i+p−j‖²−2(i−j)·(p−j), with vectors based at the disk center.
* For a minority and an external site the sum is x−s ≥ 0 by minimality.

Summing over the pairs and dividing by two gives

$$0\le7(s-1)+(E-s)+D+3(1-2s)=E+D-4.$$

This contradicts the upper bound. In particular, the previous counting example with E=3.5 and D=0.25 would require a negative weight sum at i. Its aggregate counts did not enforce this local condition.

## Verification and scope

Run `lean AnchorEight.lean` with Lean 4.33.1 and Std. [AnchorEight.lean](AnchorEight.lean) checks the coordinate inequalities, the pair case split, the sum over an arbitrary list of pairs whose endpoints are a permutation of two copies of the neighbors, and the final contradiction from the stated incidence and energy hypotheses. The geometric construction of the disk, coloring and list, the acute threshold and the global signed-distance estimates remain written inputs. No end-to-end Lean theorem for planar configurations is claimed.

This covers the 663-repeated-side pattern when all three missing sides lie on a triangle, including the three-single case. Other missing-side patterns need not have 34 full sites. The remaining sizes have not been shown realizable, and the global collision threshold is unchanged.
