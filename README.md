# Erdős 827 in Lean 4

This repository studies the five-point case of [Erdős problem 827](https://www.erdosproblems.com/827). Can one select five points from 37 in general position so that their ten triangles have pairwise distinct circumradii?

**Partial results.** The proofs constrain a hypothetical counterexample. They do not prove the full 37-point statement. The finite examples test additional assumptions and do not supply a geometric counterexample.

## Completion pairs form a matching from ten sites onward

[The matching theorem](Matching.md) concerns any five-site subset of shape rank four. Join two sites if they complete some common side among the other three sites to triangles of equal radius. In a set of at least ten sites with no rainbow five, each site of this subset has at most one partner. For an independent quartet, every outside site gives either an empty comparison matrix, one marked cell, or a full row. At eleven sites there can be at most one full row.

[Matching.lean](Matching.lean) checks four weighted graph certificates, supporting identities and the combinatorial implications. [Matching.py](Matching.py) computes the graphs using the earlier verifiers, with [Matching.txt](Matching.txt) recording the results. The geometric reduction and specialization argument remain written proofs.

## An independent quartet and a five-site limit on its hyperbola

[The new extension argument](TwoPairs.md) shows that every set of shape rank four with no rainbow five contains a quartet of shape rank four. Each such quartet determines a unique rectangular hyperbola. **If six sites lie on this curve, the entire set has at most ten sites**, including any points off the curve. This covers two complete opposite pairs with two singles and one complete pair with four singles. The [equal-radius test](TwoPairs.md#8-a-test-using-just-equal-radii) expresses a consequence using only triangle comparisons.

[TwoPairs.lean](TwoPairs.lean) checks supporting algebra and deductions. [TwoPairs.py](TwoPairs.py) uses [SevenExtension.py](SevenExtension.py) for exact calculations with two primes. [TwoPairs.txt](TwoPairs.txt) records both runs. The general rank-four case at eleven sites remains open.

## Four parameters attained on eight, nine and ten sites

[The ten-site construction](TenSites.md) attains the upper bound below for all three sizes. On the rectangular hyperbola $xy=1$, take both signs of four independent parameters. All possible additions lie on that same curve. The possible ninth sites form 19, 21, 23, 25 or 27 opposite pairs. Each ninth site admits exactly its opposite as a tenth, and no eleventh site is possible. An exact algebraic example has 23 pairs of extensions. More generally, 11 or more sites on any one rectangular hyperbola with no rainbow five have shape rank at most three.

[TenSites.lean](TenSites.lean) checks supporting algebra and five-site coverage. [TenSites.py](TenSites.py) verifies the finite-field calculations. [TenSites.txt](TenSites.txt) records both independent-parameter samples and the exact example. The rank-four question for eleven sites in the general plane remains open in this work.

## Four parameters from eight sites onward

[The seven-site extension theorem](SevenExtension.md) gives a family of seven sites with five independent shape parameters. From eight sites onward, every configuration with no rainbow five has at most **four** independent parameters after normalization. The earlier cyclic six-site family itself cannot extend to seven at full rank. For 37 sites the four-parameter bound applies at every collision count, and at 5,221 collisions even the five normalized squared radii must be algebraically dependent.

This is a computer-assisted proof. [SevenExtension.py](SevenExtension.py) computes the compatibility graphs with exact finite-field arithmetic. [Two runs](SevenExtension.txt) give the same candidate and edge counts. [SevenExtension.lean](SevenExtension.lean) checks supporting algebra, a seven-site example and the graph certificates for the first run. The specialization argument is written.

## Five parameters for sets with no rainbow five

[The dimension bound](FiveParameters.md) applies at every collision count. For any finite set in general position in which every five sites contain a repeat, the coordinates have transcendence degree at most nine over the rationals, or five after normalizing two sites. At least two entries in the seven-parameter reconstruction below are algebraic over the rest. A six-site family attains the five-parameter bound.

When a normalized five-site subset already has transcendence degree five, every further site belongs to a common list of at most 12,996 candidates. The seven-site extension theorem above shows that at most two of these candidates can coexist in a valid extension. [FiveParameters.lean](FiveParameters.lean) checks supporting algebra and finite arguments for the written proof. [FiveParameters.py](FiveParameters.py) verifies the example and tests the polynomial conditions exactly.

## Common factors and reconstruction from four sites

[The simultaneous polynomial test](SideFactors.md) gives a quintic common to all 666 side products. Its square divides at least 636 of them. The center polynomial detects each full squared radius with multiplicity two, with a possible simple root at a tangent. The same triangle incidences give a reconstruction from four sites and a dimension bound of seven up to similarity at 5,221 collisions.

[SideFactors.lean](SideFactors.lean) checks the common factor theorem from the full-site cap. [Reconstruction.lean](Reconstruction.lean) checks supporting algebra and counts for the written arguments. [SideFactors.py](SideFactors.py) provides exact tests and a reconstruction example.

## Five radii and seven common full sites

[The simultaneous condition at 5,221 collisions](FiveRadii.md) strengthens the previous one-radius result. A counterexample at this count needs five distinct radii with 31 full sites each, sharing at least seven full sites. [FiveRadii.lean](FiveRadii.lean) proves this from the geometric cap.

The six external sites can support at most eight triangles of that radius in the six-cycle case and six in the two-triangle case. [SixSites.lean](SixSites.lean) checks the count and symmetry deductions. [SixSites.py](SixSites.py) verifies sharp local examples for both graphs using exact arithmetic. Extending them to 31 full sites remains open.

## At most 31 full sites

[The fixed-radius bound and the 5,221 endpoint](CoreMoments.md) gives a written proof using nine exact linear certificates. At 31 full sites the smaller parity class must have size 9 through 13. At exactly 5,221 collisions a counterexample requires a radius with six single sides forming a six-cycle or two disjoint triangles.

[MomentChecks.lean](MomentChecks.lean) checks the linear contradictions. [CoreRanges.lean](CoreRanges.lean) checks supporting estimates. [Peak31.lean](Peak31.lean) proves the endpoint restriction from the full-site cap. See [reproduction and limits](CoreMoments.md#reproduction-and-limits) for verification commands and the remaining geometric steps.

## Earlier bound of 32 full sites and at least 5,221 collisions

[Counting circumcenters on full sites](Centers.md) gives a written proof that at any fixed radius at most 32 sites can have two completions on every incident side. This rules out the three-single-side triangle and all the earlier parity cases on 34 full sites. [Centers.lean](Centers.lean) checks the main inequalities and local counting steps.

[BeyondPeak.lean](BeyondPeak.lean) proves that a counterexample requires **at least 5,221 side–radius collisions** under two explicit pattern exclusions supplied by the written geometry. See [verification](Centers.md#verification) for the commands and the remaining formalization gap.

## Earlier steps on nearly universal radii

[The local obstruction at eight](AnchorEight.md) leaves **5, 6 or 7** as the possible smaller parity class sizes among 34 full sites. [AnchorEight.lean](AnchorEight.lean) checks the local pair counting and contradiction from explicit hypotheses.

[The external sites and the smaller parity class](ExternalBudget.md) narrows the range to **5 through 8** by weighting minority pairs in an enclosing disk. [ExternalBudget.lean](ExternalBudget.lean) checks the scalar inequalities and the remaining aggregate examples. The geometric steps are written proofs.

[Parity with missing sides](ParityDefect.md) proves that in any 34 fully repeated sites the smaller parity class has size 5 through 10. [ParityDefect.lean](ParityDefect.lean) checks the scalar argument and gives witnesses for the remaining sizes in a counting relaxation. See the note for reproduction commands and the remaining geometric steps.

## Earlier global collision count

[The global deficit and the universal radius](GlobalBudget.md) gives a written geometric proof that a counterexample needs at least 5,219 side–radius collisions. [GlobalBudget.lean](GlobalBudget.lean) checks the deficit conversion, conditional reduction and several inequalities. The geometric proof is only partially formalized. To check this extension separately from the original suite, run

```sh
lean -o RadiusCross.olean RadiusCross.lean
LEAN_PATH=. lean GlobalBudget.lean
```

## Reproduce the proofs

Use Lean 4.33.1 with Std. The repository pins this version for elan. No Mathlib checkout or external solver is needed.

```sh
lean --version
sh check.sh
```

To check a single result, run its file directly, for example `lean -j1 CrossRows.lean`. The four files in check.sh are standalone developments. Run them separately because several reuse declaration names. The larger checks may take several minutes. The script runs them sequentially and fails on compiler errors or a reported dependency on `sorryAx`.

## Where to start

| File | What it proves |
| --- | --- |
| [RadiusCross.lean](RadiusCross.lean) | The main development, from geometric constraints through the exact count of matches in 364 tests |
| [RoundDesign.lean](RoundDesign.lean) | A binary weight design and an obstruction for an encoded cyclic packing problem |
| [PairRows.lean](PairRows.lean) | Each anchor pair separately admits a local assignment under the round-robin rules |
| [CrossRows.lean](CrossRows.lean) | Explicit failed assignments, a midpoint restriction and a lower bound of three changed rows for repairing the displayed example |

The main file collects successive stages. Its introductory notes run from the latest stage back to the earliest. Historical filenames in those notes refer to earlier snapshots whose proofs are included in the cumulative file. Search for theorem names to jump to their declarations.

## The geometric argument

`Sites827.Config` represents 37 labeled points. Its hypotheses include distinct points, nonzero squared distances, no three collinear and no four concyclic. The development uses squared radii. Individual results state their field and order assumptions explicitly. `Config.Counter` says every five distinct sites contain two different triangles with equal squared radius.

Two sites form an active pair if they can complete the same side to two triangles of equal radius. An independent set contains no active pair. Under the ordered-field hypotheses, `Apex.independent18` bounds its size by 18 in a counterexample. The following counts are conditional on having such a set of size **exactly 18**.

1. `Rigid.uniqueCollision` establishes uniqueness of the equal-radius pair on five sites up to the symmetries of a collision. Each of the 17 radius classes misses a perfect matching of sides.
2. On a four-set $U$, a vertex is blocked if its partner in the missing matching for the opposite triangle lies in $U$. Write $B(U)$ for the number of blocked vertices.
3. Fix a face $abc$ of $U$. Each outside site $x$ supplies three radii from $abx$, $acx$ and $bcx$. For two outsiders $x,y$, compare the radii using different sides. Of the six comparisons, at most one is an equality by `Cross.crossCap`.
4. Before excluding the fourth vertex, there are 15 outsiders and exactly 42 matching unordered pairs. `Cross.fortyTwo` counts both orders. `Cross.faceScore` identifies the adjusted count for the 14 outsiders of the four-set.
5. The four faces give $4\binom{14}{2}=364$ tests. By `Cross.total364`, exactly $144+2B(U)$ have a visible equality. This identity allows arbitrary missing matchings.

## Scope of the experiments

The finite model labels pairs using addition modulo 17 and a distinguished eighteenth site. It prescribes particular zero-weight four-sets. The general argument does not force that model. In `CrossRows.lean`, `Round18.SixRows.atLeastThree` concerns the distance from one explicit six-row assignment. It leaves open whether a different assignment can pass all tests. The model tables are embedded directly in Lean for kernel checking.

An open direction is to characterize how the collision graphs for different triangles overlap and whether they can coexist in the geometric setting.

## Related work and provenance

This is an AI-assisted research development maintained by [janm67](https://github.com/janm67). The Lean statements and their hypotheses specify what has been checked. No priority claim is made. Related formalizations in [Left to Solve](https://github.com/lefttosolve2/open-math-agents) include [a reduction](https://github.com/lefttosolve2/open-math-agents/pull/229856) and [a proof of a subproblem](https://github.com/lefttosolve2/open-math-agents/pull/260483). This repository is independent of those submissions.

An earlier conditional argument in the main file discusses [Pinchasi's theorem on unit circles](https://doi.org/10.1007/s00454-002-2892-3). The required input is explicit in that argument. The paper itself is not formalized here.
