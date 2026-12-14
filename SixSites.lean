import Std

/- Local consequences of the six single sides. The incidence interpretation
   and the midpoint reflection law are supplied in FiveRadii.md. -/
namespace Sites827.SixSites
open Lean.Grind
set_option maxHeartbeats 2000000

-- With two disjoint triangles, every triple uses one or three single sides.
theorem twoTriangles (one three slots : Nat)
    (budget : one + 3*three ≤ 6) (account : 3*(one+three)+slots=24) :
    one+three ≤ 6 ∧ 6 ≤ slots ∧ (one+three=6 → three=0 ∧ slots=6) := by
  omega

-- In the cycle, only the two alternating triples avoid single sides.
theorem cycle (noneUsed one two slots : Nat)
    (independent : noneUsed ≤ 2) (budget : one+2*two ≤ 6)
    (account : 3*(noneUsed+one+two)+slots=24) :
    noneUsed+one+two ≤ 8 ∧
    (noneUsed+one+two=8 → noneUsed=2 ∧ one=6 ∧ two=0 ∧ slots=0) := by
  omega

-- For edge i,i+1, the third site is i+3 (u) or i+4 (v), modulo 6.
-- The alternating triples already take one slot on each short diagonal.
theorem orientation (u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5 : Nat)
    (s0 : u0+v0=1) (s1 : u1+v1=1) (s2 : u2+v2=1)
    (s3 : u3+v3=1) (s4 : u4+v4=1) (s5 : u5+v5=1)
    (d0 : u5+v2=1) (d1 : u0+v3=1) (d2 : u1+v4=1)
    (_d3 : u2+v5=1) (_d4 : u3+v0=1) (_d5 : u4+v1=1)
    (p0 : u0+u3+v5+v2=2) (p1 : u1+u4+v0+v3=2) (_p2 : u2+u5+v1+v4=2) :
    (u0=1 ∧ u1=1 ∧ u2=1 ∧ u3=1 ∧ u4=1 ∧ u5=1) ∨
    (v0=1 ∧ v1=1 ∧ v2=1 ∧ v3=1 ∧ v4=1 ∧ v5=1) := by
  omega

-- One coordinate at a time. Centers a through h belong respectively to
-- 013, 024, 025, 034, 124, 135, 145, 235.
theorem oppositePairs {K : Type} [Field K] [IsCharP K 0]
    (x0 x1 x2 x3 x4 x5 a b c d e f g h : K)
    (s02 : b+c=x0+x2) (s03 : a+d=x0+x3) (s04 : b+d=x0+x4)
    (s13 : a+f=x1+x3) (s14 : e+g=x1+x4) (s15 : f+g=x1+x5)
    (s24 : b+e=x2+x4) (s25 : c+h=x2+x5) (s35 : f+h=x3+x5) :
    x0+x3=x1+x4 ∧ x1+x4=x2+x5 := by
  grind

#print axioms orientation
#print axioms oppositePairs
end Sites827.SixSites
