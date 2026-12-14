import AnchorEight
namespace Sites827.CoreRanges
open Lean.Grind AnchorEight AnchorEight.Site
set_option maxHeartbeats 3000000

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]

-- u is the square root of r-3/4. The contact calculation gives gap.
theorem outside (u x r : K) (lo : 0 ≤ u) (hi : 2*u ≤ 1) (xp : 0 ≤ x)
    (rad : 4*u^2=4*r-3) (gap : x^2+r+2*u*x ≤ 3) : x^2 ≤ 6-5*r := by
  have b : 2*(x+u) ≤ 3 := by
    by_cases v : 2*(x+u) ≤ 3
    · exact v
    have := OrderedRing.mul_pos (show 0 < 2*(x+u)-3 by grind)
      (show 0 < 2*(x+u)+3 by grind)
    grind
  have := OrderedRing.mul_nonneg (show 0 ≤ 3-2*u-2*x by grind)
    (show 0 ≤ 3-2*u+2*x by grind)
  have := OrderedRing.mul_nonneg lo (show 0 ≤ 1-2*u by grind)
  grind

-- p,q are endpoints, o is their triangle's circumcenter.
theorem polar (x y u v s t d : K)
    (p : 4*((x-s)^2+(y-t)^2)=3)
    (q : 4*((u-s)^2+(v-t)^2)=3) :
    let m := x^2+y^2+u^2+v^2
    let w := s^2+t^2
    let h := (x-u)^2+(y-v)^2
    2*d*(m-2*w)-3*d ≤ 2*d^2*w+2*(3-h) ∧
    3*d-2*d*(m-2*w) ≤ 2*d^2*w+2*(3-h) := by
  dsimp only
  have id : (x+u-2*s)^2+(y+v-2*t)^2=3-((x-u)^2+(y-v)^2) := by grind
  have eq : 2*(x^2+y^2+u^2+v^2-2*(s^2+t^2))-3 =
      4*(s*(x+u-2*s)+t*(y+v-2*t)) := by grind
  have e := congrArg (fun z => d*z) eq
  constructor
  · have := OrderedRing.sq_nonneg (a:=d*s-(x+u-2*s))
    have := OrderedRing.sq_nonneg (a:=d*t-(y+v-2*t))
    grind
  · have := OrderedRing.sq_nonneg (a:=d*s+(x+u-2*s))
    have := OrderedRing.sq_nonneg (a:=d*t+(y+v-2*t))
    grind

theorem squareFloor (x y z : K) :
    0 ≤ x^2+y^2-x*y-z*(x+y)+z^2 := by
  have := OrderedRing.sq_nonneg (a:=x-y)
  have := OrderedRing.sq_nonneg (a:=x-z)
  have := OrderedRing.sq_nonneg (a:=y-z)
  grind

-- h=4 times the weighted center sum, L=n(n-1-e)-3ab.
theorem small32 (a r L h : K) (hi : a ≤ 9) (rho : r ≤ 1)
    (l : L=832-3*a*(32-a))
    (lower : 3*L-4*32*r-4*25*(6-5*r) ≤ h)
    (upper : h ≤ (4*r-3)*(L+20+15*a)) : False := by
  have : 211 ≤ L := by
    have := OrderedRing.mul_nonneg (show 0 ≤ 9-a by grind) (show 0 ≤ 23-a by grind)
    grind
  have := OrderedRing.mul_nonneg (show 0 ≤ 1-r by grind)
    (show 0 ≤ L+20+15*a-93 by
      have := OrderedRing.mul_nonneg (show 0 ≤ 9-a by grind) (show 0 ≤ 18-a by grind)
      grind)
  grind

theorem small31 (a r L h : K) (hi : a ≤ 7) (rho : r ≤ 1)
    (l : L=744-3*a*(31-a))
    (lower : 3*L-4*31*r-4*36*(6-5*r) ≤ h)
    (upper : h ≤ (4*r-3)*(L+30+18*a)) : False := by
  have : 240 ≤ L := by
    have := OrderedRing.mul_nonneg (show 0 ≤ 7-a by grind) (show 0 ≤ 24-a by grind)
    grind
  have := OrderedRing.mul_nonneg (show 0 ≤ 1-r by grind)
    (show 0 ≤ L+30+18*a-149 by
      have := OrderedRing.mul_nonneg (show 0 ≤ 7-a by grind) (show 0 ≤ 18-a by grind)
      grind)
  grind

-- a >= 2*e+2, with e=5 or 6 external sites.
theorem large (a b e W E D A M B C s : K)
    (size : (e=5 ∧ a+b=32) ∨ (e=6 ∧ a+b=31))
    (lo : 2*e+2 ≤ a) (ord : a ≤ b) (dp : 0 ≤ D)
    (bd : B ≤ (a+b)*e) (sides : 3*(A+M)+B=(a+b)*(a+b-1))
    (cross : 2*M+C=2*(a*b)) (energy : 6*A < 2*W+3*C)
    (radial : W ≤ (b-a)*(b-D-E))
    (low : a*s ≤ E)
    (link : 2*s ≤ 1 → 0 ≤ E+D-(a-1-e)+(a-2-2*e)*s) : False := by
  have bound : E+D < e+1 := by
    by_cases h : E+D < e+1
    · exact h
    have := OrderedRing.mul_nonneg (show 0 ≤ a by grind) (show 0 ≤ a-2*e-2 by grind)
    have := OrderedRing.mul_nonneg (show 0 ≤ b-a by grind) (show 0 ≤ D+E-(e+1) by grind)
    grind
  have v : 2*s ≤ 1 := by
    by_cases q : 2*s ≤ 1
    · exact q
    have := OrderedRing.mul_nonneg (show 0 ≤ a by grind) (show 0 ≤ 2*s-1 by grind)
    grind
  have := OrderedRing.mul_nonneg (show 0 ≤ a-2*e-2 by grind) (show 0 ≤ 1-s by grind)
  have := link v
  grind

#print axioms outside
#print axioms polar
#print axioms squareFloor
#print axioms small32
#print axioms small31
#print axioms large
end Sites827.CoreRanges
