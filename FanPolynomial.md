# Algebraic tests for two stopped blocks

This directory contains two equivalent radius encodings and a new restriction on 15 ordered grids. The original 37-site problem and the Euclidean Finset transfer remain open.

## Verified geometry

Build RadiusCross, Internal, FanPacking, FanNesting, FanGrid and FanPolynomial in that order with Lean 4.33.1.

```sh
export LEAN_PATH="$PWD"
for name in RadiusCross Internal FanPacking FanNesting FanGrid FanPolynomial
do
  lean -o "$name.olean" "$name.lean" || exit 1
done
```

All declarations below are in Sites827.Rect.Internal. Write D for squared distance and A for oriented double area. The theorem polyIff says a triple of distinct sites has squared radius R exactly when

    D(a,i) D(a,j) D(i,j) = 4 R A(a,i,j)^2.

The theorem centerIff instead introduces a displacement z from the apex to the circumcenter. Its squared norm is R and twice its scalar product with each incident site displacement equals that site's squared distance from the apex.

The following pattern can be transposed or permuted. Each letter stands for a squared radius. Only the equalities shown are needed.

| Site | x | y | u | v |
|---|---|---|---|---|
| i | B | B | E | E |
| j | B | B | C | C |
| k | F | F | C | C |

The two constant rectangles force x+y=i+j and u+v=k+j in vector coordinates. For the first rectangle, the extra equal pair at k gives a polynomial identity for i,j as completions on the side ak. The proof factors a signed cotangent sum using complex multiplication represented by coordinate pairs. The second rectangle gives the corresponding identity on ai. Their sum cancels to a nonzero area factor times a difference of scalar products.

The theorem overlapping proves that the three pairwise scalar products of i-a, j-a and k-a are equal. Thus the four points are orthocentric. The theorem fourthRadius constructs circles of equal radius for all four faces. The radius is outside the three grid colors because an edge within one block avoids the other block and the marked sites. This is a restriction on the geometry. A fourth radius is allowed.

## Reproducing the polynomial models

FanCases.txt lists the 2,594 ordered grids retained by the exploratory FanSearch.cpp test. Each line is a row-major grid. Digits 0,1,2 denote increasing squared radii and 3 denotes a missing cell. The list has 618 full and 1,976 one-hole cases. Its SHA-256 is 073572565e9527fdac641d8d8ad1d6d150c09f43673fdda60a08e3d987c027df.

Use Python 3.10+ and z3-solver (tested with 5.5.0). By default the script builds the constraints without running the solver. To export or solve the 15 overlap cases, run

```sh
python FanModels.py --forks --export models
python FanModels.py --forks --centers --export models
python FanModels.py --forks --timeout-ms 10000
python FanModels.py --case 0011001212201220 --centers --timeout-ms 10000
```

Omit --forks to generate every grid. Use --base-only to omit the unused ninth point of an overlap case and its dependent constraints. Both encodings enforce general position, all marked and forbidden cells, absence of internal edges in the three colors, and a shared-side collision within each complete block. The radius variables are positive and strictly increasing. The apex is the origin and a chosen site is (1,0) by similarity. For the overlap cases a reflection fixes the orientation. The extra midpoint, orthogonality and fourth-radius equations help expose consequences to the solver.

The solver sees the local nine sites only. It does not impose the full counterexample predicate or reconstruct the two marked sites. A satisfying assignment would still need an extension. An unknown result excludes nothing. The Python classifier, search and SMT-LIB export are outside the Lean verification boundary.

See [FanElimination.md](FanElimination.md) for the symbolic reduction and the computational exclusion of three overlap grids.
