import RadiusCross

/- Ordered pairs of different completions on a fixed side, and the
arithmetic of the parity obstruction for a universal radius. -/
namespace Sites827
open HullLoss827 Plane827 Lean.Grind
noncomputable section
open Classical
set_option maxHeartbeats 1500000
namespace Config
variable {K : Type} [Field K] [IsCharP K 0] (X : Config K)

def choicesAt (a b : V) (r : K) :=
  (ns a).filter (fun i => decide (X.tri a b i r))

def orderedAt (a b : V) (r : K) :=
  let cs := X.choicesAt a b r
  cs.flatMap (fun i => (cs.erase i).map (fun j => (i,j)))

theorem orderedAtSize (a b : V) (r : K) :
    ((X.orderedAt a b r).length : Int) = if X.degree a r b = 2 then 2 else 0 := by
  let cs := X.choicesAt a b r
  have eq : X.degree a r b = (cs.length : Int) := by
    unfold degree E
    rw [← numTot]
    rfl
  have count (xs : List V) (sub : xs ⊆ cs) :
      (xs.flatMap (fun i => (cs.erase i).map (fun j => (i,j)))).length =
      xs.length * (cs.length-1) := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      have hi := sub (by simp : i ∈ i::xs)
      have hs : xs ⊆ cs := fun _ h => sub (List.mem_cons_of_mem _ h)
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_erase_of_mem hi,
        ih hs,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]
  have h := X.cap a b r
  unfold orderedAt
  dsimp only
  rw [count cs (fun _ m => m)]
  rcases h with h|h|h
  · rw [show cs.length = 0 by omega, h]; decide
  · rw [show cs.length = 1 by omega, h]; decide
  · rw [show cs.length = 2 by omega, h]; decide

def pairCount (a b : V) := tot X.palette (fun r => ((X.orderedAt a b r).length : Int))

theorem pairEq (a b : V) : X.pairCount a b = 2*X.mult a b := by
  unfold pairCount mult
  rw [numTot,← scale]
  apply Fan.equalSum
  intro r _
  rw [X.orderedAtSize]
  split <;> decide

theorem pairCap {a b : V} (ne : b ≠ a) : X.pairCount a b ≤ 34 := by
  rw [X.pairEq]
  have h := X.singles a b ne
  unfold num at h
  omega

-- Sum on one orientation of each side, with the two completions ordered.
def deficit := tot all (fun a => tot all (fun b =>
  if a < b then 34-X.pairCount a b else 0))

theorem deficitCount : X.deficit + 2*X.collisionCount = 22644 := by
  let f (a b : V) : Int := if a < b then 34 else 0
  let g (a b : V) : Int := if a < b then X.mult a b else 0
  have row (a : V) : tot all (fun b => if a < b then 34-X.pairCount a b else 0) =
      1*tot all (f a) + (-2)*tot all (g a) := by
    rw [← linearSum]
    apply Fan.equalSum
    intro b _
    unfold f g
    rw [X.pairEq]
    split <;> omega
  have c : tot all (fun a => tot all (f a)) = 22644 := by decide +kernel
  unfold deficit
  rw [Fan.equalSum all _ _ (fun a _ => row a),linearSum _ (fun a => tot all (f a))
      (fun a => tot all (g a)),c]
  change 1*22644 + (-2)*X.collisionCount + 2*X.collisionCount = _
  omega

theorem deficitCeiling (h : X.Counter) : X.deficit ≤ 12208 := by
  have := X.deficitCount
  have := X.necessaryPeak h
  omega

theorem deficitEndpoint (h : X.Counter) (d : 12208 ≤ X.deficit) :
    ∃ r ∈ X.palette, ∀ i j : V, j ≠ i → X.degree i r j = 2 := by
  have := X.deficitCount
  obtain ⟨r,m,t⟩ := (X.universalPeak h (by omega)).2
  have e := X.twiceSides r
  exact ⟨r,m,fun i j ne => X.fullSpoke (X.saturation r (by omega) i) j ne⟩

theorem deficitRainbow (d : 12209 ≤ X.deficit) :
    ∃ ys : List V, ys.Nodup ∧ ys.length=5 ∧ ¬X.witness ys := by
  have := X.deficitCount
  exact X.rainbowPeak (by omega)

theorem deficitImproved (h : X.Counter)
    (miss : ∀ r ∈ X.palette, ∃ i j : V, j ≠ i ∧ X.degree i r j ≠ 2) :
    5219 ≤ X.collisionCount ∧ X.deficit ≤ 12206 := by
  have := X.deficitCount
  by_cases d : 12208 ≤ X.deficit
  · obtain ⟨r,m,t⟩ := X.deficitEndpoint h d
    obtain ⟨i,j,n,e⟩ := miss r m
    exact False.elim (e (t i j n))
  · omega

end Config

section Moment
variable {K : Type} [Field K] [IsCharP K 0]
    [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

-- Squared sides, with the radius-one Heron relation.
theorem acuteEnergy (x y z : K)
    (heron : 2*(x*y+y*z+z*x)-x^2-y^2-z^2 = x*y*z)
    (pos : 0 < x*y*z)
    (hx : 0 < y+z-x) (hy : 0 < x+z-y) (hz : 0 < x+y-z) :
    8 < x+y+z := by
  have e : x*y*z*(x+y+z-8) = (y+z-x)*(x+z-y)*(x+y-z) := by
    grind
  have h := OrderedRing.mul_pos (OrderedRing.mul_pos hx hy) hz
  rw [← e] at h
  have := OrderedRing.mul_pos_iff.mp h
  grind

omit [IsCharP K 0] in
theorem varianceBound (b v q xx yy xy : K)
    (b0 : 0 ≤ b) (trace : xx+yy=v)
    (cs : v^2 ≤ b*q)
    (diam : 2*b*q+2*v^2+4*(xx^2+yy^2+2*xy^2) ≤ 8*b*v) :
    3*v ≤ 4*b := by
  have t : 0 ≤ (xx-yy)^2+4*xy^2 := by
    have := OrderedRing.sq_nonneg (a:=xx-yy)
    have := OrderedRing.sq_nonneg (a:=xy)
    grind
  have e : 4*(xx^2+yy^2+2*xy^2) = 2*v^2+2*((xx-yy)^2+4*xy^2) := by
    rw [← trace]; grind
  by_cases h : 3*v ≤ 4*b
  · exact h
  have p := OrderedRing.mul_pos (show 0 < v by grind) (show 0 < 3*v-4*b by grind)
  grind
omit [IsCharP K 0] in
theorem acuteHeight (h x y s : K) (hp : 0 < h) (yp : 0 < y)
    (base : h^2+s^2=1) (short : 4*s^2 ≤ 3)
    (inside : x^2 < s^2) (circ : x^2+(y-h)^2=1) : 1 < y := by
  have t : 1 ≤ 2*h := by
    by_cases q : 1 ≤ 2*h
    · exact q
    have := OrderedRing.mul_pos (show 0 < 1-2*h by grind) (show 0 < 1+2*h by grind)
    grind
  have p : 0 < y*(y-2*h) := by grind
  have := OrderedRing.mul_pos_iff.mp p
  grind


end Moment
#print axioms acuteHeight
theorem parityContradiction (a b A M : Int)
    (n : a+b=37) (lo : 0 ≤ a) (ord : a ≤ b)
    (total : A+M=444) (mixed : M=a*b) (charge : A ≤ M)
    (moment : 3*A ≤ b*(b-a)) : False := by
  have small : a*a ≤ 37 := by
    have e : b*(b-a) + 3*(a*b) = (a+b)^2-a*a := by grind
    rw [n] at e
    omega
  by_cases h : a ≤ 7
  · have := Int.mul_nonneg (show 0 ≤ 7-a by omega) (show 0 ≤ b-7 by omega)
    have e : (7-a)*(b-7) = 7*(a+b)-49-a*b := by grind
    omega
  · have := Int.mul_nonneg (show 0 ≤ a-8 by omega) (show 0 ≤ a-8 by omega)
    have e : (a-8)*(a-8) = a*a-16*a+64 := by grind
    omega

#print axioms Config.deficitCount
#print axioms Config.deficitEndpoint
#print axioms Config.deficitRainbow
#print axioms Config.deficitImproved
#print axioms acuteEnergy
#print axioms varianceBound
#print axioms parityContradiction
end
end Sites827
