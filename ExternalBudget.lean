import Std
namespace Sites827.ExternalBudget
open Lean.Grind
set_option maxHeartbeats 1500000
section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]

-- Coordinates scaled so that the enclosing disk has radius one.
theorem obtuse (p q x y u v : K)
    (h : (p-u)*(x-u)+(q-v)*(y-v) ≤ 0) :
    u^2+v^2 ≤ p^2+q^2+x^2+y^2 := by
  have := OrderedRing.sq_nonneg (a:=p+x-u)
  have := OrderedRing.sq_nonneg (a:=q+y-v)
  grind

-- x,y are squared lengths to the external vertex. f,g are their
-- distances from the nearer endpoint of the interval [0,3].
theorem boundary (x y r f g : K)
    (fx : f ≤ x) (fy : g ≤ y) (ux : f ≤ 3-x) (uy : g ≤ 3-y) :
    ((6 ≤ r+x+y ∨ x+y ≤ r) → f+g ≤ r) ∧
    ((r+x ≤ y ∨ r+y ≤ x) → f+g ≤ 3-r) := by grind

theorem upper (a b A M B C E D W H : K)
    (n : a+b=34) (sides : 3*(A+M)+B=34*33)
    (cross : 2*M+C=2*(a*b))
    (energy : 6*A+H ≤ 2*W+3*C)
    (radial : W ≤ (b-a)*(b-D-E)) :
    2*(b-a)*(D+E)+H ≤ 2*(34+B-a*a) := by
  have eq : a*a+3*(a*b)+(b-a)*b=34*34 := by
    rw [← n]; grind
  grind

-- P,L,R count minority-only, minority-pair mixed and minority-pair
-- boundary triangles. T,Y,Z sum the minority endpoint weights over
-- their minority pairs. U sums the third-vertex weights on mixed pairs.
theorem lower (a E D P L R T Y Z U : K)
    (pairs : 3*P+L+R=a*(a-1))
    (weights : T+Y+Z=2*(a-1)*E)
    (pure : 4*P ≤ T) (mixed : U ≤ Y)
    (deficit : L-U ≤ a*D)
    (external : 2*R-Z ≤ 6*(a-E)) :
    2*(a*(a-4)+P)+Z ≤ 2*((2*a-5)*E+a*D) := by grind

theorem test (a b B E D P Z H : K)
    (n : a+b=34) (ord : a ≤ b) (d : 0 ≤ D)
    (p : 0 ≤ P) (z : 0 ≤ Z) (h : 0 ≤ H) (cap : B ≤ 102)
    (l : 2*(a*(a-4)+P)+Z ≤ 2*((2*a-5)*E+a*D))
    (u : 2*(b-a)*(D+E)+H ≤ 2*(34+B-a*a)) :
    a < 9 := by
  by_cases q : a < 9
  · exact q
  have k : 9 ≤ a := by grind
  have m := OrderedRing.mul_nonneg (show 0 ≤ a-5 by grind) d
  have r : a*(a-4) ≤ (2*a-5)*(E+D) := by grind
  have t : (34-2*a)*(E+D) ≤ 136-a*a := by
    have eq : b=34-a := by grind
    rw [eq] at u
    grind
  have := OrderedRing.mul_nonneg (show 0 ≤ 34-2*a by grind)
    (show 0 ≤ (2*a-5)*(E+D)-a*(a-4) by grind)
  have := OrderedRing.mul_nonneg (show 0 ≤ 2*a-5 by grind)
    (show 0 ≤ 136-a*a-(34-2*a)*(E+D) by grind)
  have := OrderedRing.sq_nonneg (a:=a-9)
  grind
-- If a=8, J counts minority/external incidences not on a
-- minority-pair boundary triangle. Strictness comes from core triangles.
theorem eight (E D P Z H J B : K)
    (miss : 6*E-Z ≤ J) (l : 2*(32+P)+Z ≤ 2*(11*E+8*D))
    (u : 36*(D+E)+H < 2*(34+B-64)) :
    18*P+4*H+8*(102-B) < 9*J := by grind
end

-- Quarter units for E, D and Z. Test H=1, B=102 and P=0.
-- This is only the aggregate relaxation, without coordinates.
def screen (a c e d z : Int) : Prop :=
  let b := 34-a
  let l := a*(a-4)+c/2
  let m := a*b-c/2-l
  let q := 340-l-m
  let r := 3*a-c/2
  let s := 3*b-c/2
  0 ≤ l ∧ 0 ≤ m ∧ 0 ≤ q ∧ 0 ≤ r ∧ 0 ≤ s ∧
  l+r=a*(a-1) ∧ 3*q+m+s=b*(b-1) ∧ q ≤ m+s ∧
  0 ≤ z ∧ z ≤ 6*e ∧ 6*e-z ≤ 4*c ∧ 8*r-z ≤ 6*(4*a-e) ∧
  8*a*(a-4)+z ≤ 2*((2*a-5)*e+a*d) ∧
  2*(b-a)*(d+e)+4 < 8*(136-a*a)

theorem screens :
    screen 5 0 10 1 60 ∧ screen 6 0 12 1 72 ∧ screen 7 0 14 1 84 ∧
    screen 8 12 14 1 36 := by unfold screen; decide
#print axioms screens
#print axioms eight
#print axioms obtuse
#print axioms boundary
#print axioms upper
#print axioms lower
#print axioms test
end Sites827.ExternalBudget
