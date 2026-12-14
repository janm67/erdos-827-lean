# Eliminating the apex and forcing Steiner blocks

[FanApex.lean](FanApex.lean) proves two necessary conditions for the two-block grid. The first removes 1,505 of the 2,579 codes in [FanStructure.csv](FanStructure.csv) **from the 12-mixed-pair branch**. The second gives polynomial tests on the eight outer sites for every remaining code. We have not proved that these tests exclude every realization.

## Shared partners

Write A for the apex. A hit at i with partners j,k means that Aij and Aik have equal circumradius. Define the complex product

$$P_{jk}(z)=(z-j)(z-k).$$

By the signed cotangent identity in [FanPolynomial.lean](FanPolynomial.lean), a hit is equivalent in general position to $P_{jk}(A)$ being parallel to $P_{jk}(i)$. All products are nonzero for distinct sites. Thus hits at both i and h force $P_{jk}(i)$ parallel to $P_{jk}(h)$. In particular

$$R(Aij)=R(Aik),\quad R(Ahj)=R(Ahk)
\quad\Longrightarrow\quad R(ihj)=R(ihk).$$

The two radii on the left may differ. The implication is symmetric in the three sites A,i,h in the sense that any two of the three equalities imply the third. Lean proves this in `sharedPartners` by deriving an actual `link` in the configuration. The reverse step from a polynomial equation to equal squared radii is `linkOfPair`.

For example, the code `0011001211221220` forces the block 0145 with side 01 from the first two rows. Its first two columns also force side 45 on that block, so the support is repeated. More generally, even without a constant rectangle, two forced blocks sharing three sites are incompatible with a Steiner system.

In the 12-pair case [the coverage argument](FanStructure.md) gives six possible bijections of perfect matchings. Discard any design missing a forced support or carrying two forced sides on one support. For each surviving block:

* Two hits on a parallel pair of lines force their shared side.
* Exactly one hit forbids that side, by the reverse implication.
* Four cross-block sides remain possible under this test when no side is forced.

The hole has a value outside the palette and occurs only once, so equality of digits is exact for all these tests.

| Matching bijections left | Full grid | One hole |
|---:|---:|---:|
| 0 | 420 | 1,085 |
| 1 | 108 | 324 |
| 2 | 75 | 498 |
| 6 | 6 | 63 |

Thus 189 full and 885 one-hole codes survive. Counting each grid code, design and choice of one side on each of its 12 mixed blocks separately gives 29,562,827,904 full and 309,375,461,232 one-hole assignments. The starting count was $2579\cdot6^{13}$. No side is selected on the two pure blocks in this count. These are necessary combinatorial tests only.

## Four hyperbolas

For each hit put $c=P_{jk}(i)$. With planar determinant brackets, the equation $[P_{jk}(A),c]=0$ is a row equation on

$$L(A)=(X^2-Y^2,2XY,X,Y,1),\qquad A=X+\mathrm{i}Y.$$

Its coefficients are the brackets with c of $1,\mathrm{i},-j-k,-\mathrm{i}(j+k),jk$ in that order. For any four hits form the four-by-five matrix of these rows. Let $(u,v,x,y,t)$ be its alternating maximal minors, starting with positive sign. Lean's `Apex.cramer` gives the exact vector identity

$$(u,v,x,y,t)=t L(A).$$

Thus `fourLinks` eliminates A and proves both polynomial constraints

$$ut=x^2-y^2,\qquad vt=2xy.$$

No rank assumption is needed. When $t\ne0$, the apex is uniquely determined by the four rows (`Apex.unique`). In particular, if a known outer site already solves all four equations, the quartet is impossible for a distinct apex. When all minors vanish these tests give no exclusion. [FanAsymmetric.py](FanAsymmetric.py) used these tests on six particular configurations. The Lean proof verifies the underlying identities generally.

## Refined five-set bounds

The same implication applies above 12. Count each forced pair once, retaining multiplicity when two sides have the same support. Remove all targets containing one of these supports and solve the four-subset covering problem of [FanStructure.md](FanStructure.md) on the rest. A support of size five can still be replaced by a four-subset for this relaxation. A constant rectangle has already been charged for both its sides. Adding a further rectangle penalty would double count.

For the conditional bound at 12, restrict the triple-cover calculation of FanStructure to the surviving matching bijections. The resulting bounds count additional pairs beyond the reserved 37 for full grids or 32 for one-hole grids. The mixed-only column counts pairs covering mixed outer five-sets. These bounds do not assert geometric attainability.

The unconditional additional bound rises for 409 full and 1,100 one-hole codes relative to FanStructure. The smallest bounds remain 14 and 16 respectively. Among codes still permitting 12 mixed pairs, 66 one-hole codes gain one in the conditional bound.

| Mixed lower bound | Full | One hole |
|---:|---:|---:|
| 12 | 189 | 885 |
| 13 | 176 | 498 |
| 14 | 123 | 342 |
| 15 | 66 | 123 |
| 16 | 24 | 54 |
| 17 | 24 | 66 |
| 19 | 6 | 0 |
| 20 | 1 | 2 |

## Reproduction

Build the prerequisites as in [FanPolynomial.md](FanPolynomial.md) and check the previous table as in [FanStructure.md](FanStructure.md). With Lean 4.33.1 and the same Python dependencies run

```sh
LEAN_PATH="$PWD" lean FanApex.lean
python FanApex.py
```

[FanApex.py](FanApex.py) uses the previous lower bounds as starting points. It identifies codes up to row and column permutations, transposition and color relabeling for this computation. There are 457 distinct inputs after this step. [FanApex.csv](FanApex.csv) reports forced pairs, remaining matching bijections, the mixed and additional lower bounds, the conditional additional bound at 12 (blank if excluded) and the number of mixed side assignments. The finite enumeration and SAT bounds are outside Lean. The Lean results use the project's abstract Config hypotheses and report only propext, Classical.choice and Quot.sound.
