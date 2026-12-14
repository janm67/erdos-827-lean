# A planar Steiner quadruple system of equal circumradii

**Yes for the exact set of four-site supports.** Eight points in general position can have shared-side equal-radius collisions on exactly the 14 blocks of S(3,4,8). The construction below attains the smallest possible number of shared-side collisions among centrally symmetric realizations. It does not attain the 12 mixed pairs in [the minimum-cover argument](FanStructure.md). Attainability of that tighter condition without central symmetry remains open.

## Integer witness

| Label | Coordinates | Opposite label | Coordinates |
|---|---|---|---|
| 0 | (−8, 1) | 4 | (8, −1) |
| 1 | (7, 6) | 5 | (−7, −6) |
| 2 | (8, 3) | 6 | (−8, −3) |
| 3 | (−5, −2) | 7 | (5, 2) |

Use the binary labels 0 through 7. A four-set is a block exactly when the bitwise XOR of its labels is zero. Every triple has one completion, the XOR of its three labels, so there are 56/4 = 14 blocks. Each five-set contains exactly one block. Two blocks cannot share a triple, and the 14 blocks have 4 extensions each, accounting for all 56 five-sets.

For sites a,b,c the verifier compares squared radii using

$$4R^2=\frac{|a-b|^2|b-c|^2|c-a|^2}{\det(b-a,c-a)^2}.$$

There are no collinear triples and no concyclic quadruples. The table lists every shared-side collision. For example, 0123 with side 01 means triangles 012 and 013 have the same radius. Entries in the last column are squared radii.

| Block(s) | Common side(s), in block order | Squared radius |
|---|---|---:|
| 0123, 4567 | 01, 45 | 65 |
| 0167, 2345 | 01, 45 | 85 |
| 0257, 1346 | 27, 36 | 1105 |
| 0356, 1247 | 36, 27 | 5 |
| 0145 | 04 and 15 | 8125/121 and 10625/121 |
| 0246 | 04 and 26 | 4225/64 and 4745/64 |
| 0347 | 04 and 37 | 5525/49 and 2465/49 |
| 1256 | 15 and 26 | 7225/81 and 6205/81 |
| 1357 | 15 and 37 | 5525/16 and 1885/16 |
| 2367 | 26 and 37 | 35405 and 14065 |

Thus 32 five-sets have one equal-radius pair and 24 have two. No pair meeting in just one vertex contributes a further equality. There are also equalities between disjoint triangles, which cannot occur inside a five-set.

## Why the minimum case needs asymmetry

In any centrally symmetric eight-point set there are four opposite pairs. Each choice of two such pairs gives a parallelogram. Its half-turn exchanges the two triangles on each diagonal, giving two distinct equal-radius pairs on the same support. There are six distinct such supports. If a Steiner system is present, each of its 14 blocks needs a pair. Each parallelogram adds at least one pair beyond this count, whether or not its support is a Steiner block. Hence at least 20 shared-side pairs are necessary, and this example has exactly 20.

For a split into two complementary Steiner blocks, the 12 other blocks each contain two points from each side. Of the six parallelogram supports at most two can be the two pure blocks. Therefore at least four extra mixed pairs are forced even if some parallelograms fall outside the system. The example has 16 mixed pairs for three unordered splits and 18 for the other four. In particular central symmetry rules out equality in the 12-pair mixed bound. The same counting argument rules out even a single parallelogram on a mixed support at equality.

## Can this example take a ninth site?

The exact calculation in [FanSteiner.py](FanSteiner.py) rules out an apex A in general position giving an eligible grid for **any of the 35 unordered four-plus-four splits** of these coordinates.

At least 15 of 16 cells must be marked with three colors, each occurring at least five times. At least six of the eight rows and columns are full, and each full line has a repeated color. Thus at least six distinct tests of the following kind must hold. For i in one block and j,k in the other, equality of the radii of Aij and Aik requires

$$\det((A-j)(A-k),(i-j)(i-k))=0,$$

where juxtaposition inside the determinant denotes complex multiplication. By the sine rule the two directed angles subtended by Ai at j and k have equal absolute sines. The equal-angle case modulo π is forbidden by nonconcyclicity, leaving the opposite-angle relation above.

For each split, enumerate the 48 tests. Parametrize the locus of the first satisfied test. Write $b=j-k$, $v=tb+\mathrm{i}b$, $c=(i-j)(i-k)$, where $\mathrm{i}$ denotes the imaginary unit. Every direction from j except that of jk occurs for some real t. The omitted direction is forbidden by general position. Substitution of $A=j+sv$ gives

$$s=-\det(vb,c)/\det(v^2,c).$$

Here s is nonzero. Simultaneous vanishing of the numerator and denominator would require b parallel to v, which is impossible. After clearing denominators the remaining tests are univariate polynomials. The script counts identities separately and factors every nonzero polynomial over the rationals. A common solution requires an irreducible factor shared often enough to reach six tests. The verifier checks that the identities alone never suffice.

Discard factors forcing a zero denominator, collinearity or concyclicity, and quadratic factors with negative discriminant. For 33 splits there are no remaining candidates. For the other two, direct comparison of all 16 squared cell radii modulo each surviving factor gives fewer than 15 entries belonging to classes of size at least five. This excludes the required grid. The argument concerns this example and its similarities only.

## Verification

Run the following from the repository root with Lean 4.33.1 and Python 3.12.

```sh
lean FanSteiner.lean
python -m pip install python-flint==0.9.0
python FanSteiner.py
```

[FanSteiner.lean](FanSteiner.lean) imports only Std. The kernel checks the integer general-position tests, the Steiner incidences, the exact four- and five-site multiplicities and the mixed counts. All five declarations report only propext. Interpretation of the determinant and radius formulas, the general symmetry bound and the apex exclusion are outside the Lean certificate.
