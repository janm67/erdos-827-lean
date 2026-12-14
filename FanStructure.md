# Five-set coverage outside the 15 orthocentric overlaps

**Result.** Each of the 609 remaining full grids needs at least 14 additional equal-radius triangle pairs. Each of the 1,970 one-hole grids needs at least 16. In 2,175 of the 2,579 grids the lower bound is at least 18. The smallest bound in either category forces a Steiner quadruple system on the eight block sites.

These are necessary conditions under five-set coverage. They do not by themselves eliminate any grid. The minima computed by SAT are exact for a covering problem that forgets the coordinates. [Six asymmetric examples](FanAsymmetric.md) attain the eight-site minimum of 12 mixed pairs. Geometric attainability of the grid bounds with a ninth site remains open.

## Counting convention

Write P and Q for the two disjoint four-site blocks, with indices 0–3 and 4–7, and use index 8 for the apex. A marked cell records the radius of a triangle consisting of the apex and one site in each block. Digit 3 denotes a hole outside the palette. Assume the general position and block collision hypotheses of [FanPolynomial.md](FanPolynomial.md). Require every five of the nine sites to contain two distinct triangles of equal circumradius.

Count unordered pairs of distinct triangles of equal radius among the 84 triangles. A class of k triangles contributes k(k−1)/2 pairs. The **support** of a pair is the union of its sites. It has size four for triangles sharing a side, five for triangles sharing just one vertex, and six for disjoint triangles. Only the first two can witness five-set coverage.

Reserve the following pairs before counting additional ones.

* Each full grid has color counts 6,5,5 in some order. This supplies 35 equal pairs among the marked triangles. A one-hole grid has counts 5,5,5 and supplies 30.
* Reserve one shared-side pair inside each block. These supply two further pairs.

Thus the bounds on total pairs are at least 51 for full grids and 48 for one-hole grids. In particular these numbers count pairs, not different radius values.

## The 48 mixed five-sets

There are 24 five-sets of type three P sites and two Q sites, and 24 of the opposite type. No reserved pair covers any of these. Let X count pairs with support of type 2+2, Y those with support 3+1 or 1+3, and Z those with support exactly one of these 48 five-sets. Then

$$4X+3Y+Z\ge 48.$$

A 2+2 support has four possible extensions, a 3+1 support has three mixed extensions and a five-site support has one. Therefore at least 12 mixed pairs are needed. If exactly 12 suffice, all must have 2+2 supports and each target is covered exactly once.

**Rigidity at 12.** Fix a pair of P sites. Among the four triples in Q, each must contain exactly one Q pair selected with that P pair. Each Q pair is in two triples, so two Q pairs are selected. They must be disjoint, since otherwise one triple would contain both. The same holds with P,Q interchanged. Consequently complementary P pairs select the same perfect matching of Q, and the three perfect matchings of P correspond bijectively to the three of Q. There are exactly six choices.

Adding P and Q themselves to the 12 supports gives 14 quadruples in which every three-site subset occurs exactly once, a Steiner quadruple system S(3,4,8). This argument is independent of the grid enumeration.

## Adding the apex

A five-set consisting of the apex and four block sites is already covered if the four sites are one block or contain two cells of the same marked color. Otherwise it becomes a further target. There are between 4 and 16 of these targets for full grids and between 8 and 26 for one-hole grids.

Let k be the minimum number of four-site subsets needed to cover all targets by containment. This is a lower bound for additional pairs. A five-site support covers only itself and can be replaced in the relaxation by any four of its sites. Six-site supports can be ignored. Neither change increases the required number.

A constant 2-by-2 rectangle contributes an extra unit beyond k. By the rectangle identity in FanPolynomial its two row sites and two column sites have the same midpoint in pairs. Half-turn symmetry gives two distinct equal-radius pairs on that same four-site support, one for each diagonal. They contain no apex and are outside the reserved pairs. Removing one of them does not reduce coverage. Different rectangles have different supports. Thus for r such rectangles at least **k+r** extra pairs are necessary.

| Extra lower bound k+r | Full | One hole |
|---:|---:|---:|
| 14 | 6 | 0 |
| 15 | 17 | 0 |
| 16 | 57 | 26 |
| 17 | 151 | 147 |
| 18 | 213 | 440 |
| 19 | 144 | 713 |
| 20 | 21 | 609 |
| 21 | 0 | 32 |
| 22 | 0 | 3 |
| Total | 609 | 1,970 |

The three grids needing at least 22 extra pairs are `0012012112202103`, `0012022112302101` and `0012032112102102`.

## Consequences at equality

Only six full codes have bound 14, and only 26 one-hole codes have bound 16. All 32 have no constant rectangle. For their six target-system representatives we enumerated every minimum cover, allowing five-site supports explicitly and with no dominance pruning. All use one of the six Steiner designs and either two or four further four-site supports containing the apex. There are no five-site choices. At equality duplicated supports or disjoint triangle pairs would leave fewer than k effective supports, which is impossible.

For example, full code `0011010220022121` at 14 extra pairs forces supports 0368 and 1578 in addition to the design. This even identifies the two radius equations. With R denoting squared circumradius and indices written in any order, they are

$$R(8,0,3)=R(6,0,3),\qquad R(8,5,7)=R(1,5,7).$$

Indeed no extra pair at equality can involve a marked triangle. Another triangle of that color would have to meet every marked triangle of the color in a side. Without the apex it can contain at most two cross-block edges. With the apex the two other sites meet at most four marked edges of the color by the degree-two bound. Both are fewer than five. For the two indicated supports, removing the marked triangles leaves precisely the displayed choices.

For any grid with no constant rectangle one can also condition on having precisely 12 mixed pairs. After choosing a design, each further useful support is an apex and a triple, or a singleton five-set replaceable by such a support. Solve the resulting triple-cover problem for the remaining apex targets. For 52 grids this improves k by one or two. In those cases, achieving k requires at least 13 mixed pairs. A constant rectangle already rules out the 12-pair case because it repeats a support.

## Reproduction

The inputs are the 2,594 codes in FanCases.txt minus the 15 identified by FanModels.forks. A coverage problem depends only on the list of further apex targets up to permutations within blocks and block exchange. Canonicalizing these lists gives 452 classes. This coarser equivalence is used only for the cover calculation. Rectangle counts are taken from the original grid.

* [FanStructure.py](FanStructure.py) checks matching upper and lower bounds. [FanCoverBases.txt](FanCoverBases.txt) supplies one explicit cover per class, found by integer programming. Each line starts with a representative grid followed by four-site supports.
* For each proposed size k the verifier checks the supplied cover directly and asks CaDiCaL whether at most k−1 supports suffice, using one clause per target and a totalizer cardinality bound. For this test alone, supports dominated by another support can be discarded. The solver must return UNSAT in every class. Tight-case enumeration instead blocks each cover and continues until exhaustion.
* [FanStructure.csv](FanStructure.csv) gives every grid, its representative, the number of apex targets, rectangle count, k, bounds on extra and total pairs, the conditional bound at 12 mixed pairs, and the extreme cover count and intersection where applicable. Read grid codes as text to preserve leading zeroes. A blank conditional field indicates that 12 mixed pairs are impossible. The extreme columns concern only the 32 codes above.

Run with Python 3.12 from the repository root. The SAT verification is computational and has not been formalized in Lean.

```sh
python -m pip install numpy==2.3.5 python-sat==1.9.dev27 z3-solver
python FanStructure.py --jobs 4
```

The optional --summary-only flag rebuilds the table without verifying lower bounds or exhaustive tight-case claims. Use the full run to check the results.

[An integer realization](FanSteiner.md) has precisely the 14 Steiner collision supports. Central symmetry forces extra pairs, and these coordinates cannot be extended to a marked grid.
