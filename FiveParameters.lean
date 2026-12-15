import RadiusCross

/- Algebraic and finite steps for FiveParameters.md. The passage from
   transcendence degree to mobile sites and their labels is written. -/
namespace Sites827.FiveParameters
open Plane827 Lean.Grind
noncomputable section
set_option maxHeartbeats 3000000

section Algebra
variable {K : Type} [Field K]

-- Real and imaginary parts of (x-p)(x-q).
def direction (p q x : Pt K) : Pt K :=
  ((x.1-p.1)*(x.1-q.1)-(x.2-p.2)*(x.2-q.2),
   (x.1-p.1)*(x.2-q.2)+(x.2-p.2)*(x.1-q.1))

def cross (u v : Pt K) := u.1*v.2-u.2*v.1

theorem normDirection (p q x : Pt K) :
    let v := direction p q x
    v.1^2+v.2^2 = d x p*d x q := by
  dsimp only [direction,d]
  grind

theorem directionIdentity (p q x y : Pt K) :
    cross (direction p q x) (direction p q y) =
      dotAt x y p * area x y q + dotAt x y q * area x y p := by
  unfold cross direction dotAt area
  grind

theorem cotSquare (p x y : Pt K) :
    d x p*d y p = dotAt x y p^2 + area x y p^2 := by
  unfold d dotAt area
  grind

-- Converse for squared circumradii after clearing the area factors.
theorem ofDirection (p q x y : Pt K)
    (h : cross (direction p q x) (direction p q y) = 0) :
    d x p*d y p * area x y q^2 = d x q*d y q * area x y p^2 := by
  rw [directionIdentity] at h
  rw [cotSquare, cotSquare]
  have t : dotAt x y p * area x y q = -(dotAt x y q * area x y p) := by grind
  have sq := congrArg (fun z : K => z^2) t
  grind

theorem equalDirection [IsCharP K 0] (X : Config K) {a b p q : V} {s : K}
    (pq : p ≠ q) (u : X.tri a b p s) (v : X.tri a b q s) :
    cross (direction (X.pt p) (X.pt q) (X.pt a))
      (direction (X.pt p) (X.pt q) (X.pt b)) = 0 := by
  have g := ((X.spec a b p s).mp u).1
  have h := ((X.spec a b q s).mp v).1
  have hp := X.general a b p g.1 g.2.1 g.2.2
  have hq := X.general a b q h.1 h.2.1 h.2.2
  have eq := (X.pairedCot pq u v).2
  unfold Config.cot cotS at eq
  have np : area (X.pt a) (X.pt b) (X.pt p) ≠ 0 := by
    unfold noncol at hp; unfold area; grind
  have nq : area (X.pt a) (X.pt b) (X.pt q) ≠ 0 := by
    unfold noncol at hq; unfold area; grind
  rw [directionIdentity]
  grind

-- In a frame p=0, q=1 the nondegenerate direction locus has equation
-- x^2-y^2-x+t*(2*x-1)*y=0. Substitute x=u*y.
theorem slope (x y u t : K) (xy : x=u*y) (ny : y ≠ 0)
    (curve : x^2-y^2-x+t*(2*x-1)*y=0) :
    (u^2+2*t*u-1)*y = u+t := by
  subst x
  grind

theorem denominator (u t y : K) (real : 1+t^2 ≠ 0)
    (eq : (u^2+2*t*u-1)*y = u+t) : u^2+2*t*u-1 ≠ 0 := by
  intro zero
  rw [zero] at eq
  grind

def conic (a b c d e f x y : K) := a*x^2+b*x*y+c*y^2+d*x+e*y+f

-- A second conic, multiplied by the square of the slope denominator.
theorem substituted (u t a b c d e f y : K)
    (point : (u^2+2*t*u-1)*y=u+t) :
    (u^2+2*t*u-1)^2 * conic a b c d e f (u*y) y =
      (a*u^2+b*u+c)*(u+t)^2 + (d*u+e)*(u+t)*(u^2+2*t*u-1) +
        f*(u^2+2*t*u-1)^2 := by
  rw [← point]
  unfold conic
  grind

theorem constantTerm (t f : K) (real : 1+t^2 ≠ 0)
    (h : f*((-t)^2+2*t*(-t)-1)^2=0) : f=0 := by grind

theorem cubic (u t a b c d e : K) :
    (a*u^2+b*u+c)*(u+t)+(d*u+e)*(u^2+2*t*u-1) =
      (a+d)*u^3+(a*t+b+2*t*d+e)*u^2+(b*t+c-d+2*t*e)*u+c*t-e := by grind

theorem proportional (t a b c d e : K) (real : 1+t^2 ≠ 0)
    (h3 : a+d=0) (h2 : a*t+b+2*t*d+e=0)
    (h1 : b*t+c-d+2*t*e=0) (h0 : c*t-e=0) :
    b=2*a*t ∧ c= -a ∧ d= -a ∧ e= -a*t := by
  have k : (1+t^2)*(c+a) = 0 := by grind
  grind

-- A degenerate direction locus through 0,1 has only the perpendicular
-- bisector left after collinear points have been excluded.
theorem perpendicular (x y : K) (ny : y ≠ 0)
    (f : (2*x-1)*y=0) : 2*x=1 := by grind

-- A nonzero quadratic part with trace zero determines a unique center.
theorem centerUnique [IsCharP K 0] (a b x y u v : K) (real : a^2+b^2 ≠ 0)
    (l : a*x+b*y=a*u+b*v) (m : b*x-a*y=b*u-a*v) :
    x=u ∧ y=v := by
  have := Plane827.linear a b b (-a) (x-u) (y-v) (by grind) (by grind) (by grind)
  grind
end Algebra

-- If both mobiles share a fixed circle, any witness must use an
-- anchor of that circle. At most one anchor can be on the circle.
theorem sharedCircle (onCircle : Fin 4 → Prop)
    (unique : ∀ i j, onCircle i → onCircle j → i=j)
    (cover : ∀ i, ∃ j, onCircle j ∧ j ≠ i) : False := by
  obtain ⟨j,h,_⟩ := cover 0
  obtain ⟨k,g,n⟩ := cover j
  exact n (unique k j g h)

-- Otherwise, in the five-set omitting i,
-- a repeat either uses x or is supported on the remaining anchors and y.
-- The former needs a fixed pair of anchors, the latter omits just one index.
theorem fourDeletions (usesX soloY : Fin 4 → Prop)
    (cover : ∀ i, usesX i ∨ soloY i)
    (needed : ∃ p q, p ≠ q ∧ ¬usesX p ∧ ¬usesX q)
    (unique : ∀ p q, soloY p → soloY q → p=q) : False := by
  obtain ⟨p,q,hp,u,v⟩ := needed
  exact hp (unique p q ((cover p).resolve_left u) ((cover q).resolve_left v))

-- Labels 0,1,2 stand for the three unordered anchor pairs. Label 3
-- stands for a site carrying no pair. A witness either uses two copies
-- of i, or uses one copy with two sites on a common fixed circle.
def covered (i a b c : Fin 4) : Prop :=
  (a=i ∧ b=i) ∨ (a=i ∧ c=i) ∨ (b=i ∧ c=i) ∨
  (a=i ∧ b=c) ∨ (b=i ∧ a=c) ∨ (c=i ∧ a=b)

theorem threePairs (a b c : Fin 4) (p : covered 0 a b c)
    (q : covered 1 a b c) (r : covered 2 a b c) : False := by
  unfold covered at *
  omega

-- k independent pairs of coordinates are maximal. The last three
-- inequalities below are the mobile-site exclusions in the written proof.
theorem rankBound (k free : Nat) (small : k ≤ 4)
    (few : k ≤ 2 → free ≤ 4)
    (three : k = 3 → free ≤ 2)
    (four : k = 4 → free ≤ 1) :
    2*k+free ≤ 9 ∧ (2*k+free=9 → k=4 ∧ free=1) := by omega

theorem normalizedBound (ambient shape : Nat) (h : ambient ≤ 9)
    (similarity : ambient=shape+4) : shape ≤ 5 := by omega

-- Seven entries of the earlier reconstruction tuple. Any maximal
-- algebraically independent sublist leaves at least two dependent entries.
theorem dropTwo (radii extra : Nat) (hr : radii ≤ 5) (he : extra ≤ 2)
    (cap : radii+extra ≤ 5) :
    2 ≤ (5-radii)+(2-extra) ∧ (radii=5 → extra=0) := by omega

-- Sum of the degree budgets for a single four-site test.
theorem degreeBudget : 24*2 + 12*4 + 3*6 = 114 ∧ 114*114 = 12996 := by decide

-- Component counts for the finite extension argument. The geometric
-- bounds on a single component come from Bézout's theorem.
theorem component (h n : Nat) (size : h ≤ 114)
    (cases : n ≤ h*114 ∨ n ≤ h*h ∨ n ≤ h*(h-1)) : n ≤ h*114 := by
  rcases cases with a|b|c
  · exact a
  · exact Nat.le_trans b (Nat.mul_le_mul_left h size)
  · exact Nat.le_trans c (Nat.mul_le_mul_left h (by omega))

theorem total (xs : List (Nat × Nat))
    (size : (xs.map Prod.fst).sum ≤ 114)
    (bound : ∀ x ∈ xs, x.2 ≤ x.1*114) :
    (xs.map Prod.snd).sum ≤ 12996 := by
  suffices (xs.map Prod.snd).sum ≤ (xs.map Prod.fst).sum*114 by omega
  clear size
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have t := bound x (by simp)
    have u := ih (fun y hy => bound y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons]
    omega

#print axioms equalDirection
#print axioms ofDirection
#print axioms proportional
#print axioms sharedCircle
#print axioms fourDeletions
#print axioms threePairs
#print axioms rankBound
#print axioms total
end
end Sites827.FiveParameters
