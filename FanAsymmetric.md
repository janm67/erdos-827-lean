# The eight-site minimum is sharp

There are six pairwise nonsimilar planar examples in [the verifier](FanAsymmetric.py). Each has eight distinct sites, no three collinear, no four concyclic and 28 distinct distances. Across the 56 triangles, exactly 14 unordered pairs have equal circumradius. Each of the 14 Steiner blocks supports one such pair. Every five-set contains exactly one pair.

For each of the seven splits into complementary Steiner blocks there are two internal and 12 mixed pairs. This attains [the mixed lower bound](FanStructure.md). None of these six examples admits a ninth site giving a three-color radius grid with at least 15 marked cells, even allowing all 35 unordered splits. The general nine-site problem remains open.

## One example

Rounded coordinates for example 3 are shown below. The verifier defines the exact witness by an existence certificate in a small box. The decimals alone need not satisfy the equalities.

| Label | x | y |
|---|---:|---:|
| 0 | 0 | 0 |
| 1 | 1 | 0 |
| 2 | −1.726260026 | 0.374090937 |
| 3 | −0.991894107 | −2.345170671 |
| 4 | 0.163767269 | −1.867586620 |
| 5 | −0.322454227 | −1.257176301 |
| 6 | −0.682140979 | −1.083323045 |
| 7 | 1.221315904 | 0.527311924 |

Each row below gives complementary blocks and the shared side in each block. For instance, triangles 062 and 064 have equal radii.

| Block | Side | Complement | Side |
|---|---|---|---|
| 0246 | 06 | 1357 | 13 |
| 0145 | 14 | 2367 | 23 |
| 0347 | 37 | 1256 | 12 |
| 0123 | 13 | 4567 | 45 |
| 0257 | 57 | 1346 | 13 |
| 0167 | 67 | 2345 | 23 |
| 0356 | 56 | 1247 | 12 |

## Why twelve equations suffice

Identify the plane with the complex numbers. For side ab and completions c,d use

$$F_{ab;cd}=\Im((a-c)(a-d)\overline{(b-c)(b-d)}).$$

Vanishing says the two directed angles subtended by ab sum to zero modulo π. Hence the absolute sines agree and the sine rule gives equal radii. Conversely the only other possibility would be equal directed angles modulo π, excluded by nonconcyclicity.

For an unordered edge uv put $w_{uv}=(u-v)/\overline{(u-v)}$. The equation is equivalent to $w_{ac}w_{ad}/(w_{bc}w_{bd})=1$. Encode this monomial by its vector of 28 integer exponents. The verifier checks two integer relations among the 14 vectors for each example. Each relation has last nonzero coefficient 1, with distinct last indices. Thus the omitted equations follow in increasing index order by multiplication and inversion. No choice of angle branch or extraction of roots is needed.

The blocks are ordered as in the table, reading each row left to right. Each digit of a key selects a side in zero-based lexicographic order within the sorted block. To find examples we searched assignments with dependent exponent vectors and solved numerically. Verification uses only the saved seeds, relations and keys.

## Existence and exclusions

Normalize sites 0 and 1 to 0 and 1. The remaining six complex sites supply 12 real variables. Let F denote the 12 retained polynomials and J their real Jacobian. Numerical Newton steps select a dyadic center m. Let B be the closed box used by the program around m, with coordinate radii approximately $10^{-40}$. A dyadic approximate inverse M of J(m) is checked to have nonzero determinant. Using outward interval enclosures, the verifier checks

$$m-MF(m)+(I-MJ(B))(B-m)\subset\operatorname{int}(B).$$

The integral of the Jacobian on the segment from m to any point of B belongs entrywise to J(B). Thus the displayed enclosure contains the image of B under $x\mapsto x-MF(x)$. Brouwer's fixed point theorem gives a zero of F because M is invertible.

Throughout B we exclude zero for the triangle determinants and for the imaginary parts of $(a-c)(b-d)\overline{(a-d)(b-c)}$ on all quadruples. We compare all 1,540 pairs of squared circumradii using the determinant formula in [FanSteiner.md](FanSteiner.md). All 1,526 undesignated differences exclude zero. The designated equalities follow from the equations at the root. Every triple belongs to one XOR-zero block, so the pairs involve disjoint sets of triangles and give 42 distinct radii. Distinct distances force every symmetry to fix every edge individually. The six intervals for the squared diameter divided by the squared minimum distance are pairwise disjoint.

## Excluding a ninth site

With at most one hole there are at least three full rows and three full columns. Each full line has four entries in at most three colors and hence a repeated radius. For a line indexed by i and partners j,k this requires

$$\det((A-j)(A-k),(i-j)(i-k))=0.$$

Here A is the proposed apex and the determinant is the real planar determinant. Two lines using the same j,k require parallel second factors since A differs from j,k. We discard pairs violating this condition.

For $A=X+\mathrm{i}Y$ each equation is linear on the vector

$$(X^2-Y^2,2XY,X,Y,1).$$

For two rows and two columns form the matrix of four equations. Its alternating maximal minors give a vector $(u,v,x,y,t)$ in the kernel. If rank is four this vector is proportional to the displayed vector for any solution. In lower rank all minors vanish. In either case we must have

$$ut=x^2-y^2,\qquad vt=2xy.$$

The verifier rejects a quartet if either residual excludes zero. When t excludes zero, a known common solution among the eight sites also rules out a distinct apex by uniqueness. Each equation contains sites i,j,k and also any fourth site guaranteed by a designated collision with i as the other endpoint of the shared side.

For each split we enumerate every choice of three lines on either side and one partner pair per line. A candidate must pass all nine ways to choose two lines on each side. No selection survives. This only rules out extensions of the six certified examples and their similarities.

## Reproduction

Run with Python and Arb via python-flint.

```sh
python -m pip install python-flint==0.9.0
python FanAsymmetric.py
```

Successful completion checks all six examples at 512-bit precision. This is a computer-assisted proof outside Lean.
