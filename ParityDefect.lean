import GlobalBudget

namespace Sites827.ParityDefect
open Lean.Grind
set_option maxHeartbeats 1000000

-- A and M count acute and mixed core triangles. B counts triangles
-- with exactly two core vertices, C those on a cross-color core side.
structure Counts (n a b A M B C : Int) : Prop where
  size : a+b=n
  small : 0 ≤ a
  order : a ≤ b
  nonneg : 0 ≤ C
  sides : 3*(A+M)+B=n*(n-1)
  cross : 2*M+C=2*(a*b)
  charge : A ≤ M+(B-C)

theorem chargeBound {n a b A M B C : Int} (h : Counts n a b A M B C) :
    n*(n-1)+6*C ≤ 6*(a*b)+4*B := by
  obtain ⟨_,_,_,_,s,c,t⟩ := h
  omega

-- W is the signed squared-distance sum on unordered core pairs.
-- All scalar counts in this lemma are interpreted in the ground field.
section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]

theorem signedBound (n a b A M B C W : K)
    (size : a+b=n) (sides : 3*(A+M)+B=n*(n-1))
    (cross : 2*M+C=2*(a*b))
    (lower : 8*A ≤ 2*W+4*C) (upper : 3*W ≤ 4*(b-a)*b) :
    a*a ≤ n+B := by
  have eq : n*(n-1) = a*a + 3*(a*b)+(b-a)*b-n := by rw [← size]; grind
  grind

theorem upperEnergy (a b va vb gap W : K)
    (ha : 0 ≤ a) (ord : a ≤ b) (v : 0 ≤ va) (g : 0 ≤ gap)
    (cap : 3*vb ≤ 4*b)
    (centers : W=(b-a)*(vb-va)-a*b*gap) : 3*W ≤ 4*(b-a)*b := by
  have d : 0 ≤ b-a := by grind
  have := OrderedRing.mul_nonneg d (show 0 ≤ 4*b-3*vb by grind)
  have := OrderedRing.mul_nonneg d v
  have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ha (show 0 ≤ b by grind)) g
  grind
-- The minority variance and centroid penalty at a=11, b=23.
-- D = Va + 11*gap, V = Vb, P = number of minority acute triangles,
-- L = number of mixed triangles with a minority pair.
theorem eleven (V D P L U F : K)
    (budget : 29+D ≤ V) (cap : 3*V ≤ 92)
    (pure : 4*P ≤ 11*D) (links : 77 ≤ 3*P+L)
    (obtuse : U ≤ 22*D)
    (moment : 2300*F ≤ 3220*V - 200*V^2 + 89401)
    (weighted : 8*L ≤ 10*U+55*F) : False := by
  have sq := OrderedRing.sq_nonneg (a:=V-29)
  grind
theorem elevenBudget (W va V gap B : K)
    (g : 0 ≤ gap) (cap : B ≤ 102)
    (lower : 4*(34*33-B-3*11*23) ≤ 3*W)
    (centers : W=12*(V-va)-253*gap) : 29+(va+11*gap) ≤ V := by
  grind

theorem radialMoment (V Q F : K) (fourth : 23*Q+2*V^2 ≤ 92*V)
    (shift : 100*F=100*Q-260*V+3887) :
    2300*F ≤ 3220*V - 200*V^2 + 89401 := by grind

theorem radialWeight (w t : K) (l : 0 ≤ w) (u : w ≤ 11) :
    800*w ≤ 1000*w*t + 55*(10*t-13)^2 := by
  have := OrderedRing.mul_nonneg l (OrderedRing.sq_nonneg (a:=10*t-3))
  have := OrderedRing.mul_nonneg (show 0 ≤ 11-w by grind)
    (OrderedRing.sq_nonneg (a:=10*t-13))
  grind

theorem obtuseRadius (p q x y u v : K)
    (h : (p-u)*(x-u)+(q-v)*(y-v) ≤ 0) :
    u^2+v^2 ≤ (p^2+q^2)+(x^2+y^2) := by
  have := OrderedRing.sq_nonneg (a:=p+x-u)
  have := OrderedRing.sq_nonneg (a:=q+y-v)
  grind
end

-- A single color class of s full sites. Each external site belongs
-- to at most s triangles having two vertices in this class.
theorem classCap (s P R : Int) (pos : 0 < s) (sides : s*(s-1)=3*P+R)
    (charge : P ≤ R) (outside : R ≤ s*(37-s)) : s ≤ 29 := by
  by_cases q : 30 ≤ s
  · have := Int.mul_nonneg (show 0 ≤ s-30 by omega) (show 0 ≤ s by omega)
    grind
  omega

theorem threeOutside {a b A M B C : Int} (h : Counts 34 a b A M B C)
    (energy : a*a ≤ 34+B) (cap : B ≤ 102)
    (large : b ≤ 29) (refine11 : a ≠ 11) : 5 ≤ a ∧ a ≤ 10 := by
  have := h.size
  by_cases v : 12 ≤ a
  · have := Int.mul_nonneg (show 0 ≤ a-12 by omega) (show 0 ≤ a+12 by omega)
    grind
  omega

-- Feasibility in the coarse counting relaxation only, with B=102,C=0.
def feasible (a : Int) : Prop :=
  let b := 34-a
  ∃ P Q L R : Int, 0 ≤ P ∧ 0 ≤ Q ∧ 0 ≤ L ∧ 0 ≤ R ∧
    Counts 34 a b (P+Q) (L+R) 102 0 ∧ a*a ≤ 136 ∧
    a*(a-1)=3*P+L+3*a ∧ b*(b-1)=3*Q+R+3*b ∧
    P ≤ L+3*a ∧ Q ≤ R+3*b

theorem survivors (a : Int) (l : 5 ≤ a) (u : a ≤ 10) : feasible a := by
  have e : a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 := by omega
  rcases e with e|e|e|e|e|e <;> subst a <;> unfold feasible
  · refine ⟨1,194,2,143,?_⟩
    repeat first | constructor | decide
  · refine ⟨4,168,0,168,?_⟩
    repeat first | constructor | decide
  · refine ⟨7,144,0,189,?_⟩
    repeat first | constructor | decide
  · refine ⟨10,122,2,206,?_⟩
    repeat first | constructor | decide
  · refine ⟨15,100,0,225,?_⟩
    repeat first | constructor | decide
  · refine ⟨20,80,0,240,?_⟩
    repeat first | constructor | decide

#print axioms chargeBound
#print axioms signedBound
#print axioms upperEnergy
#print axioms elevenBudget
#print axioms radialMoment
#print axioms radialWeight
#print axioms obtuseRadius
#print axioms eleven
#print axioms classCap
#print axioms threeOutside
#print axioms survivors
end Sites827.ParityDefect
