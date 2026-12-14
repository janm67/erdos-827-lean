# Direction constraints on 108 full grids

The 108 full [FanApex](FanApex.md) codes with a unique matching bijection give 18 patterns, each occurring six times, under transposition, permutations within the two blocks and renaming colors. We use only equality of colors. Renaming need not preserve radius order.

[FanAngles.csv](FanAngles.csv) counts each pattern once. Start with one shared side per mixed Steiner block, respecting all the shared-partner restrictions. For the extended count also designate one shared side on each pure block. More than one pure collision is allowed, so a configuration might have multiple designations.

| Scope | Before | After the short relations | Removed |
|---|---:|---:|---:|
| Mixed sides | 357,179,760 | 308,898,274 | 48,281,486 |
| Mixed and two pure sides | 12,858,471,360 | 10,321,750,860 | 2,536,720,500 |

All 18 patterns survive. These are counts of choices passing a necessary test. [FanUnique.md](FanUnique.md) separately eliminates the apex coordinates in any valid realization.

## Integer elimination

Let $D_{ij}$ be the unoriented direction of edge ij modulo π. Use the 36 edges of the nine sites, with apex 8. A collision on side ab with completions x,y gives the integer row

$$D_{ax}+D_{ay}-D_{bx}-D_{by}=0\pmod\pi.$$

This follows by the equal-sine criterion and exclusion of concyclicity. Conversely this relation suffices for equality. The grid hits give fixed rows with a equal to 8. Eliminate their unit pivots by integer row operations. If a row has no unit pivot the program skips it. This can only weaken the filter.

For each pattern, [FanAngles.py](FanAngles.py) combines up to four variable side rows from distinct blocks with coefficients plus or minus one. A choice is forbidden when this forces any of the following:

* Equal directions at a common vertex, implying collinearity.
* A vanishing alternating sum around a four-cycle, implying concyclicity by the cross ratio.
* A mixed collision outside the designated sides. At 12 every mixed collision on four sites must be the unique designated one on a Steiner block. If the forced row is an available option the program forbids choosing any *other* side for that block together with the premises.
* A hit on an apex edge in a mixed quartet that the grid forbids. This includes equality between a marked triangle and an internal apex triangle, excluded by the stopped-grid hypotheses.

The sum search uses two lists of zero, one or two terms. Each reduced integer vector is encoded as a polynomial evaluated at 4096. Absolute coefficients are checked below 100 before summation. A difference of four signed rows and a target has absolute coefficients below 500. Thus a zero evaluation implies a zero vector by successive reduction modulo 4096. This is exact integer arithmetic.

Each resulting conflict specifies a forbidden partial choice. The program drops supersets of earlier conflicts. To count, branch on one block, discard incompatible conflicts and remove the chosen literal in matching conflicts. An empty conflict rules out a branch. When no conflicts remain, multiply the remaining option counts. The mixed-only column ignores conflicts involving a pure designation. The extended column counts both pure choices explicitly.

Run `python FanAngles.py` with the dependencies in [FanStructure.md](FanStructure.md). The program checks each initial count against FanApex.csv and writes the table. The calculation is outside Lean.
