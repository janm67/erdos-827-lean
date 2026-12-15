import FiveRadii

/- The side product is represented by its list of monic linear factors,
   retaining multiplicity. Products are evaluated over the ground field. -/
namespace Sites827
open HullLoss827 Plane827 Lean.Grind
noncomputable section
open Classical
set_option maxHeartbeats 3000000
namespace Config
variable {K : Type} [Field K]

def evalFactors (t : K) : List K → K
  | [] => 1
  | x :: xs => (t-x) * evalFactors t xs

theorem evalPerm (t : K) {xs ys : List K} (h : xs.Perm ys) :
    evalFactors t xs = evalFactors t ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [evalFactors,ih]
  | swap => simp only [evalFactors]; grind
  | trans _ _ i j => exact i.trans j

theorem evalAppend (t : K) (xs ys : List K) :
    evalFactors t (xs++ys) = evalFactors t xs * evalFactors t ys := by
  induction xs with
  | nil => simp only [evalFactors,List.nil_append]; grind
  | cons x xs ih => simp only [List.cons_append,evalFactors,ih]; grind

omit [Field K] in
theorem extractOnce (rs xs : List K) (nd : rs.Nodup) (pos : ∀ r ∈ rs, 0 < xs.count r) :
    ∃ ys, xs.Perm (rs++ys) := by
  induction rs generalizing xs with
  | nil => exact ⟨xs,List.Perm.refl _⟩
  | cons r rs ih =>
    obtain ⟨nr,n⟩ := List.nodup_cons.mp nd
    have hr := List.count_pos_iff.mp (pos r (by simp))
    obtain ⟨ys,h⟩ := ih (xs.erase r) n (by
      intro q hq
      have ne : q ≠ r := by rintro rfl; contradiction
      rw [List.count_erase_of_ne ne]
      exact pos q (by simp [hq]))
    exact ⟨ys,(List.perm_cons_erase hr).trans (h.cons r)⟩

variable [IsCharP K 0] (X : Config K)
def sideRoots (a b : V) := ((ns a).erase b).map (X.rad a b)

theorem sideLength (a b : V) (ne : b ≠ a) : (X.sideRoots a b).length=35 := by
  rw [sideRoots,List.length_map,List.length_erase_of_mem ((mem _ _).mpr ne),len]

theorem rootCount (a b : V) (r : K) (ne : b ≠ a) :
    ((X.sideRoots a b).count r : Int) = X.degree a r b := by
  rw [sideRoots,List.count_eq_length_filter,List.filter_map,List.length_map,← X.cardinal]
  have ok : ((ns a).erase b).filter ((fun x => x == r) ∘ X.rad a b) = X.complete a b r := by
    have e : ((ns a).erase b).filter ((fun x => x == r) ∘ X.rad a b) =
        ((ns a).erase b).filter (testP (fun c => X.tri a b c r)) := by
      apply List.filter_congr
      intro c hc
      have p := ((nd a).mem_erase_iff.mp hc)
      have := (mem a c).mp p.2
      have g : good a b c := by unfold good; grind
      by_cases er : X.rad a b c = r <;> simp [testP,X.spec,g,er]
    rw [e]
    let f := testP (fun c => X.tri a b c r)
    have fb : f b = false := by simp [f,testP,X.spec,good]
    have aux (ys : List V) : (ys.erase b).filter f = ys.filter f := by
      induction ys with
      | nil => simp
      | cons c cs ih =>
        by_cases ec : c=b
        · subst c; simp [fb]
        simp [ec,List.filter_cons,ih]
    exact aux _
  rw [ok]

theorem sideConstant {α : Type} (xs : List α) (v : Int) :
    tot xs (fun _ => v) = xs.length*v := by
  induction xs with
  | nil => simp [tot]
  | cons a xs ih => simp only [tot,List.map_cons,List.sum_cons,List.length_cons] at *; grind

theorem sixSupport {r : K} (h : X.sixSingles r) {a b : V} (ne : b ≠ a) :
    0 < X.degree a r b := by
  have t := slackAt all (fun i => 1*X.singlesAt i r+1*X.q i r) (fun _ => 36)
      (fun i _ => by have := (X.rowCountOne i r).2; omega) a (List.mem_finRange a)
  rw [linearSum _ (fun i => X.singlesAt i r) (fun i => X.q i r),
      sideConstant,show all.length=37 from List.length_finRange] at t
  change 1*X.totalSingles r + 1*X.Q r + 36 ≤ _ at t
  have := X.twiceSides r
  unfold sixSingles at h
  have eq : X.singlesAt a r + X.q a r = 36 := by have := (X.rowCountOne a r).2; omega
  unfold singlesAt q at eq
  rw [numTot,numTot] at eq
  let f (i : V) : Int := if X.degree a r i=1 then 1 else 0
  let g (i : V) : Int := if X.degree a r i=2 then 1 else 0
  have s := slackAt (ns a) (fun i => 1*f i+1*g i) (fun _ => 1)
    (fun i _ => by unfold f g; split <;> split <;> omega) b ((mem a b).mpr ne)
  rw [linearSum _ f g,sideConstant,len] at s
  have u : tot (ns a) f + tot (ns a) g = 36 := by
    refine Eq.trans ?_ eq
    congr 1 <;> apply Fan.equalSum <;> intro i hi <;> first | unfold f | unfold g
    all_goals split <;> omega
  by_cases b1 : X.degree a r b=1
  · omega
  by_cases b2 : X.degree a r b=2
  · omega
  rw [show f b=0 from if_neg b1,show g b=0 from if_neg b2] at s
  omega

def sharedDouble (rs : List K) (a b : V) := ∀ r ∈ rs, X.degree a r b=2

omit [IsCharP K 0] in
theorem sharedRow (rs : List K) (sz : rs.length=5) (a : V) :
    tot rs (X.q a) ≤ 144 + num (ns a) (X.sharedDouble rs a) := by
  let f (b : V) (r : K) : Int := if X.degree a r b=2 then 1 else 0
  let g (b : V) : Int := if X.sharedDouble rs a b then 1 else 0
  have t := boundedSum (ns a) (fun b => 1*tot rs (f b)+(-1)*g b) 4 (by
    intro b
    have low (i : K) : f b i ≤ 1 := by unfold f; split <;> omega
    unfold g
    split
    · have h := boundedSum rs (f b) 1 low
      omega
    next h =>
      unfold sharedDouble at h
      obtain ⟨r, hr, nq⟩ := (not_forall.mp h).imp (fun _ t => Classical.not_imp_iff_and_not.mp t)
      have t := slackAt rs (f b) (fun _ => 1) (fun i _ => low i) r hr
      have z : f b r = 0 := if_neg nq
      rw [sideConstant,z] at t
      omega)
  rw [linearSum _ (fun b => tot rs (f b)) g,exchange _ _ f,len] at t
  have eq : tot rs (X.q a) = tot rs (fun r => tot (ns a) (fun b => f b r)) := by
    apply Fan.equalSum
    intro r _
    unfold q
    rw [numTot]
    apply Fan.equalSum
    intro b _
    unfold f
    split <;> omega
  rw [← eq] at t
  rw [numTot]
  change _ ≤ 144 + tot (ns a) g
  omega

theorem sharedBound (rs : List K) (sz : rs.length=5)
    (h : ∀ r ∈ rs, X.sixSingles r) :
    1272 ≤ tot all (fun a => num (ns a) (X.sharedDouble rs a)) := by
  have t := boundedSum all (fun a => 1*tot rs (X.q a)+(-1)*num (ns a) (X.sharedDouble rs a)) 144
    (by intro a; have := X.sharedRow rs sz a; omega)
  rw [linearSum _ (fun a => tot rs (X.q a)) (fun a => num (ns a) (X.sharedDouble rs a)),
      exchange all rs X.q, show all.length=37 from List.length_finRange] at t
  have e : tot rs X.Q = tot rs (fun _ => 1320) := by
    apply Fan.equalSum
    intro r hr
    rw [X.twiceSides,(h r hr).2.1]; decide
  rw [sideConstant,sz] at e
  unfold Q at e
  rw [e] at t
  generalize tot all (fun a => num (ns a) (X.sharedDouble rs a)) = n at *
  omega

theorem sideDivision (rs : List K) (nd : rs.Nodup) (sz : rs.length=5)
    (h : ∀ r ∈ rs, X.sixSingles r) {a b : V} (ne : b ≠ a) :
    ∃ ys : List K, ys.length = 30 ∧ (X.sideRoots a b).Perm (rs ++ ys) ∧
      (∀ t, evalFactors t (X.sideRoots a b) = evalFactors t rs * evalFactors t ys) ∧
      (X.sharedDouble rs a b → ∃ zs : List K, zs.length = 25 ∧ ys.Perm (rs ++ zs) ∧
        ∀ t, evalFactors t (X.sideRoots a b) = (evalFactors t rs)^2 * evalFactors t zs) := by
  obtain ⟨ys,hy⟩ := extractOnce rs (X.sideRoots a b) nd (by
    intro r hr
    have := X.sixSupport (h r hr) ne
    have := X.rootCount a b r ne
    omega)
  have len := hy.length_eq
  rw [X.sideLength a b ne,List.length_append,sz] at len
  refine ⟨ys,by omega,hy,fun t => (evalPerm t hy).trans (evalAppend t rs ys),?_⟩
  intro hd
  obtain ⟨zs,hz⟩ := extractOnce rs ys nd (by
    intro r hr
    have one : rs.count r = 1 := by
      have l := (List.perm_cons_erase hr).count_eq r
      have n : (rs.erase r).count r = 0 :=
        List.count_eq_zero.mpr (fun hm => (nd.mem_erase_iff.mp hm).1 rfl)
      rw [List.count_cons,n] at l
      simpa using l
    have e := hy.count_eq r
    rw [List.count_append,one] at e
    have := X.rootCount a b r ne
    have := hd r hr
    omega)
  have len2 := hz.length_eq
  rw [List.length_append,sz] at len2
  refine ⟨zs,by omega,hz,?_⟩
  intro t
  rw [evalPerm t hy,evalAppend,evalPerm t hz,evalAppend]
  grind

/-- All 666 sides share the quintic. It divides twice on at least 1,272
    oriented sides, including every spoke at seven or more common sites. -/
theorem quinticEndpoint (cap : ∀ r ∈ X.palette, X.fullAt r ≤ 31)
    (bad : X.Counter) (sm : X.collisionCount ≤ 5221) :
    ∃ rs : List K, rs.Nodup ∧ rs.length = 5 ∧
      (∀ r ∈ rs, r ∈ X.palette ∧ X.sixSingles r) ∧
      7 ≤ num all (fun a => ∀ r ∈ rs, X.q a r = 36) ∧
      1272 ≤ tot all (fun a => num (ns a) (X.sharedDouble rs a)) ∧
      ∀ a b : V, b ≠ a →
        (∃ ys : List K, ys.length = 30 ∧ (X.sideRoots a b).Perm (rs ++ ys) ∧
          (∀ t, evalFactors t (X.sideRoots a b) = evalFactors t rs * evalFactors t ys) ∧
          (X.sharedDouble rs a b → ∃ zs : List K, zs.length = 25 ∧ ys.Perm (rs ++ zs) ∧
            ∀ t, evalFactors t (X.sideRoots a b) = (evalFactors t rs)^2 * evalFactors t zs)) := by
  obtain ⟨rs,nd,sz,h,c⟩ := X.sevenCommon cap bad sm
  have g : ∀ r ∈ rs, X.sixSingles r := fun r hr => (h r hr).2
  exact ⟨rs,nd,sz,h,c,X.sharedBound rs sz g,fun _ _ ne => X.sideDivision rs nd sz g ne⟩

#print axioms quinticEndpoint
end Config
end
end Sites827
