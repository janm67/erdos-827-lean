# The external sites and the smaller parity class

**Result.** In any choice of 34 full sites among the 37 sites of [ParityDefect](ParityDefect.md), the smaller parity class has size **5 through 8**. This applies when the three non-repeated sides form a triangle. It does not cover three missing sides on more than three vertices.

A full site has two distinct completions at the fixed radius on every incident side. Assume no three sites collinear and no four concyclic. Use the parity coloring and shortest-side charge proved in [ParityDefect](ParityDefect.md). They give two core classes of sizes a ≤ b, a+b=34, b ≤ 29. Core triangles at this radius are monochromatic acute or mixed obtuse with the exceptional color at the obtuse vertex.

## A disk and an upper bound

Scale the fixed circumradius to √3/2. Every distance from a full site to another site is strictly less than √3 because two different circumcenters exist. The 34 core sites fit in a closed unit disk. Indeed the center of their smallest enclosing disk lies in the convex hull of its contact points, since otherwise a small move toward that hull would shrink the disk. In the plane it is therefore supported by a diameter or by three contacts surrounding the center (triangulate the hull). In the latter case the largest central gap is between 120 and 180 degrees, so its chord is at least √3 times the disk radius.

Take this center as origin and write tᵢ for the squared norm of core site i. Define

$$E=\sum_{i\text{ minority}}t_i,\qquad D=\sum_{i\text{ majority}}(1-t_i).$$

Both are nonnegative. Put sign +1 on the majority and −1 on the minority. For the signed sum W of squared core distances over unordered pairs, expansion gives

$$W=(b-a)(b-D-E)-\left\|\sum_i s_i p_i\right\|^2.$$

As before, A,M count acute and mixed core triangles. B counts triangles on two core sites and one external site, C those among B on a cross-color pair. All counts concern the fixed circumradius. Then

$$3(A+M)+B=34\cdot33,\qquad 2M+C=2ab,\qquad B\le102.$$

Keep the external distances. In each boundary triangle write x,y for squared lengths to the external vertex and r for the squared core side. Sum f(x)+f(y) over these triangles to obtain H, where f(x)=min(x,3−x).

The local parity rule applies to the two core vertices because all three crossings there are transverse and the two core circles have well-defined colors. For equal colors the triangle is acute or obtuse at the external vertex. Thus r+x+y>6 or r>x+y, giving r ≥ f(x)+f(y). For different colors a core vertex is obtuse, so r < |x−y| and 3−r ≥ f(x)+f(y). Here the acute sum bound is the [unit-radius inequality](GlobalBudget.md) multiplied by 3/4.

Every core side occurs twice. Each acute core triangle contributes more than 6, each mixed core triangle a positive amount. There are core triangles since B ≤ 102. Hence 2W > 6A−3C+H. Eliminating A,M,C gives

$$ (b-a)(E+D)+H/2 < 34+B-a^2\le136-a^2. \tag{1}$$

## Counting weighted minority pairs

Let P count minority-only triangles, L core triangles with exactly two minority vertices, and R boundary triangles on a minority pair. For each minority pair occurrence sum its two endpoint weights t. Write T,Y,Z for these sums in the three respective categories. Then

$$3P+L+R=a(a-1),\qquad T+Y+Z=2(a-1)E.$$

* T ≥ 4P. The three squared sides of an acute triangle sum to more than 6 and to at most three times the sum of its squared norms by expansion. Each vertex occurs in two pairs.
* Let U sum the majority vertex weights in the L triangles. Then U ≤ Y. For a triangle with minority vertices p,q and majority vertex j, the difference ‖p‖²+‖q‖²−‖j‖² equals ‖p+q−j‖²−2(p−j)·(q−j), positive by obtuseness. Also L−U ≤ aD since each majority vertex occurs at most a times by counting its incident minority sides twice.
* **2R−Z ≤ 6(a−E).** Sum the nonnegative weights 1−t over the minority endpoints in R. Each such vertex has only three external neighbors, with two uses per side.

Adding these estimates gives

$$ a(a-4)+P+Z/2\le (2a-5)E+aD. \tag{2}$$

Since a ≥ 5, equations (1) and (2) imply

$$ (34-2a)a(a-4)\le(2a-5)(136-a^2).$$

The left side minus the right is **37(a−9)²+258(a−9)+5**, strictly positive for a ≥ 9. In particular at a=9 the lower bound on 13(E+D) is 45 and the upper bound is 715/16, a gap of 5/16. This excludes 9 and 10 without needing a fourth-moment approximation.

## What survives

Let J count uses of minority-to-external sides outside the R triangles, so J=6a−2R. Since t ≤ 1, 6E−Z ≤ J. At a=8, (1) and (2) imply

$$18P+4H+8(102-B)<9J.$$

In particular, if the three external sites form a triangle of the chosen radius and each external pair has only one completion, then B=102 and J=C. Indeed no triangle uses two external sites and one core site. Thus C must be positive and even.

The following examples pass the aggregate inequalities in `screen` with B=102, H=1 and P=0. They need not be realizable as designs or coordinates.

| a | C | E | D | Z |
|---|---|---|---|---|
| 5 | 0 | 2.5 | 0.25 | 15 |
| 6 | 0 | 3 | 0.25 | 18 |
| 7 | 0 | 3.5 | 0.25 | 21 |
| 8 | 12 | 3.5 | 0.25 | 9 |

[ExternalBudget.lean](ExternalBudget.lean) checks the scalar estimates, the elimination of a ≥ 9, the extra inequality at 8 and the table. Run `lean ExternalBudget.lean` with Lean 4.33.1 and Std. The disk, parity, incidence sums, geometric hypotheses and assembly into a theorem about configurations remain written. The global collision threshold is unchanged.
