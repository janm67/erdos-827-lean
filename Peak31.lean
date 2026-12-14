import BeyondPeak

-- Adapt the global estimates from BeyondPeak.lean at S = 5221.
namespace Sites827
open HullLoss827 LinkSlots Plane827 Lean.Grind
noncomputable section
open Classical
set_option maxHeartbeats 3000000
namespace Config
variable {K : Type} [Field K] [IsCharP K 0] (X : Config K)

def sixSingles (r : K) : Prop :=
  X.fullAt r = 31 ∧ X.repeatedSides r = 660 ∧ X.totalSingles r = 12

theorem sevenCharge (r : K) (h : 30 ≤ X.fullAt r) :
    13*(1332-X.Q r)+6*(37-X.fullAt r) ≤ X.extra r := by
  have t := sumFloor (fun a => 13*X.q a r+6*X.fullFlag a r) (fun a => X.excess a r)
    1 474 (by
      intro a
      have l := X.allNear r 30 h (by decide) a
      have := (X.localFine a r (by omega)).2.2.1
      have := (X.dense a r (by omega)).2.1 l
      have := (X.dense a r (by omega)).2.2.1 l
      have := (X.limits a r).2.2.1
      have := (X.residue a r).1
      unfold fullFlag
      split <;> omega)
  rw [linearSum _ (fun a => X.q a r) (fun a => X.fullFlag a r)] at t
  change 37*474-1*(13*X.Q r+6*X.fullAt r) ≤ X.extra r at t
  omega

theorem range31 (S H T A B C Z : Int) (J : Nat)
    (floorZ : 1800*B+(-1597)*C ≤ Z) (h : 0 ≤ H) (p : 0 ≤ A)
    (cost : 4568760+5*T+596*H+276*(J:Int) ≤ 896*S ∧
      4568760+5*Z ≤ 876*S+10*(8*B*H)-596*H-116*(J:Int))
    (bounds : Z ≤ T ∧ 4*T ≤ 5*Z+14*A ∧ 2*(2*S)+(-2664)*C ≤ 1*Z ∧
      2106000*B+(-1866240)*C+(-180)*(2*S) ≤ 1080*Z ∧
      4127760*B+1866240*C+(-4500)*(2*S)+6660*A ≤ 1080*Z)
    (light : 3116880*B + (-2340)*(2*S) + 6660*A ≤ 864*T) (band : 2106000*B+(-1866240)*C+(-180)*(2*S) ≤ 864*T) (sm : S ≤ 5221) (bc : C ≤ B) (lo : 5214 ≤ S) :
    B=8 ∧ C=8 ∧ Z ≤ 2401 := by
  have upper (k : Int) (le : B ≤ k) : 8*B*H ≤ 8*k*H := by
    have := Int.mul_nonneg (show 0 ≤ 8*k-8*B by omega) h
    rw [Int.sub_mul] at this
    omega
  by_cases a : B ≤ 7
  · have := upper 7 a; omega
  by_cases b : B ≤ 8
  · have := upper 8 b
    have eq : C=8 := by omega
    subst C
    by_cases cut : H ≤ 163 <;> omega
  by_cases c : B ≤ 9
  · have := upper 9 c; by_cases h : C ≤ 7 <;> omega
  by_cases d : B ≤ 10
  · have := upper 10 d; by_cases h : C ≤ 7 <;> omega
  by_cases e : B ≤ 11
  · have := upper 11 e; by_cases h : C ≤ 7 <;> omega
  by_cases f : B ≤ 12
  · have := upper 12 f; by_cases h : C ≤ 7 <;> omega
  have := upper 13 (by omega)
  omega

theorem small31 (r : K) (l : 1286 ≤ X.Q r) (u : X.Q r ≤ 1326)
    (cap : X.fullAt r ≤ 31) (no : ¬X.sixSingles r) :
    8*(1332-X.Q r)+114 ≤ X.extra r ∧ 13*(1332-X.Q r)+274 ≤ 2*X.extra r ∧ 203+(1332-X.Q r) ≤ X.extra r := by

  by_cases h : X.fullAt r ≤ 12
  · by_cases ex : ∃ a, X.q a r=36
    · obtain ⟨a,ha⟩ := ex
      have := X.flagPrice r 30 (fun i => (X.residue i r).2 (X.reaches ha i))
      omega
    · have t := mono all (fun i => 15*X.q i r) (fun i => 16*X.excess i r) (by
        intro i _
        have d := X.density i r
        rw [fullFlag,if_neg (show X.q i r ≠ 36 from fun e => ex ⟨i,e⟩)] at d
        omega)
      rw [scale,scale] at t
      change 15*X.Q r ≤ 16*X.extra r at t
      omega
  have mid := X.midSize r (by omega)
  by_cases h2 : X.fullAt r ≤ 21
  · omega
  have hi := X.allNear r 22 (by omega) (by decide)
  have pos := X.flagPrice r 30 (fun a => (X.residue a r).2 (by have := hi a; omega))
  have p := X.floorPrice r 10 (fun a => (X.dense a r (hi a)).1)
  by_cases h3 : X.fullAt r ≤ 25
  · omega
  have hi1 := X.allNear r 26 (by omega) (by decide)
  have low : 94*(37-X.fullAt r)-31*(1332-X.Q r) ≤ X.extra r := by
    have t := sumFloor (fun a => (-31)*X.q a r+94*X.fullFlag a r) (fun a => X.excess a r)
      1 (-1022) (by
        intro a
        have := (X.residue a r).1
        have := (X.limits a r).2.2.1
        have := (X.dense a r (by have := hi1 a; omega)).2.2
        unfold fullFlag
        split <;> omega)
    rw [linearSum _ (fun a => X.q a r) (fun a => X.fullFlag a r)] at t
    change 37*(-1022)-1*((-31)*X.Q r+94*X.fullAt r) ≤ X.extra r at t
    omega
  have single := X.singleCharge r (by omega)
  by_cases tiny : 1321 ≤ X.Q r
  · omega
  obtain ⟨cb,ce,ck,cf⟩ := X.oneStats r
  have parity := X.twiceSides r
  unfold sixSingles at no
  have p1 := X.floorPrice r 12 (fun a => (X.sharper a r (hi1 a)).1)
  by_cases h4 : X.fullAt r ≤ 27
  · omega
  have hi2 := X.allNear r 28 (by omega) (by decide)
  have p2 := X.floorPrice r 13 (fun a => (X.localFine a r (hi1 a)).2.1 (hi2 a))
  by_cases h5 : X.fullAt r ≤ 29
  · omega
  have rg := X.sevenCharge r (by omega)
  omega

theorem row31 (r : K)
    (cap : X.fullAt r ≤ 31) (no : ¬X.sixSingles r) :
    let d := 1332-X.Q r
    1800*X.major r + (-1597)*X.big r ≤ X.net r ∧
    (900 ≤ X.Q r → (184 < d → 1170 ≤ X.net r) ∧
      (d ≤ 184 → 11*d+274 ≤ 2*X.net r ∧
       (7*d+114 ≤ X.net r ∨ 11*d+538 ≤ 2*X.net r))) := by
  dsimp only
  have u : X.Q r ≤ 1326 := by
    have ub := boundedSum all (fun a => 1*X.q a r + (-1)*X.fullFlag a r) 35 (by
      intro a
      have := (X.limits a r).2.2.1
      unfold fullFlag
      split <;> omega)
    rw [linearSum _ (fun a => X.q a r) (fun a => X.fullFlag a r),
        show all.length=37 from List.length_finRange] at ub
    change 1*X.Q r + (-1)*X.fullAt r ≤ _ at ub
    omega
  have ⟨l,_,prod⟩ := X.radiusBound r
  have w := X.netRow r
  have t := X.rowShortfall r
  have eq : X.net r = X.G r + 2*X.volume r - 4*X.Q r -
      2*(if X.Q r < 468 then X.volume r else 0) := by unfold net tax; omega
  unfold major big
  by_cases a : X.Q r < 468
  · rw [if_pos a] at eq
    rw [if_neg (by omega),if_neg (by omega)]
    have := Int.mul_nonneg l (show 0 ≤ 468-X.Q r by omega)
    have : 0 ≤ X.net r := by grind
    omega
  rw [if_neg a] at eq
  rw [if_pos (by omega)]
  by_cases b : X.Q r < 900
  · rw [if_neg (by omega)]
    have := Int.mul_nonneg (show 0 ≤ X.Q r-468 by omega) (show 0 ≤ 900-X.Q r by omega)
    have : 1800 ≤ X.net r := by grind
    omega
  rw [if_pos (by omega)]
  by_cases k : X.Q r < 1102
  · have := Int.mul_nonneg (show 0 ≤ X.Q r-900 by omega) (show 0 ≤ 1101-X.Q r by omega)
    have : 1170 ≤ X.net r := by grind
    omega
  by_cases h : X.Q r < 1148
  · have := X.netGraph r (by omega)
    omega
  have g := X.sharpGraph r (by omega)
  by_cases sm : X.Q r < 1286
  · omega
  have := X.small31 r (by omega) u cap no
  omega

theorem endpoint5221 (cap : ∀ r ∈ X.palette, X.fullAt r ≤ 31)
    (bad : X.Counter) (sm : X.collisionCount ≤ 5221) :
    ∃ r ∈ X.palette, X.sixSingles r := by
  apply Classical.byContradiction
  intro neg
  have no (r : K) (hr : r ∈ X.palette) : ¬X.sixSingles r := fun v => neg ⟨r, hr, v⟩
  have bc (r : K) (_ : r ∈ X.palette) : X.big r ≤ X.major r := by
    unfold big major; split <;> split <;> omega
  have cost (r : K) (hr : r ∈ X.palette) := (X.row31 r (cap r hr) (no r hr)).1
  have fl := mono X.palette _ _ cost
  rw [linearSum _ X.major X.big] at fl
  have h := (Shadow37.Cube.witnesses X.cube 4 X.layer).2.1
  obtain ⟨b,c,z⟩ := range31 _ _ _ _ _ _ _ _ fl h X.minorPrice.1 (X.netDual bad)
    X.netTotals X.lightCost X.bandCost (by omega) (mono _ _ _ bc) (X.necessaryConcentration bad)
  have row (r : K) (hr : r ∈ X.palette) :
      11*X.defectMass r+274*X.major r ≤ 2*X.net r ∧
      (7*X.defectMass r+114*X.major r ≤ X.net r ∨
       11*X.defectMass r+538 ≤ 2*X.net r) := by
    have e := slackAt _ _ _ bc r hr
    rw [b,c] at e
    have v := slackAt _ _ _ cost r hr
    rw [linearSum _ X.major X.big,b,c] at v
    have y := X.row31 r (cap r hr) (no r hr)
    unfold defectMass minor major big at *
    by_cases q : X.Q r < 468
    · rw [if_pos q,if_neg (by omega)]
      rw [if_neg (show ¬468 ≤ X.Q r by omega),if_neg (by omega)] at y
      omega
    rw [if_pos (show 468 ≤ X.Q r by omega)] at e v ⊢
    have t : 900 ≤ X.Q r := by
      by_cases k : 900 ≤ X.Q r
      · exact k
      rw [if_neg k] at e
      omega
    rw [if_neg q]
    rw [if_pos t] at v
    have m := y.2 t
    have l := m.2 (by omega)
    omega
  have d := X.defectMassTotal
  rw [b] at d
  have := X.minorPrice.1
  by_cases allsmall : ∀ r ∈ X.palette, 7*X.defectMass r+114*X.major r ≤ X.net r
  · have f := mono _ _ _ allsmall
    rw [linearSum _ X.defectMass X.major,b] at f
    omega
  obtain ⟨r,hr,l⟩ := not_forall.mp allsmall |>.imp (by
    intro x h
    exact Classical.not_imp_iff_and_not.mp h)
  have f := slackAt X.palette (fun i => 11*X.defectMass i+274*X.major i)
    (fun i => 2*X.net i) (fun i hi => (row i hi).1) r hr
  rw [linearSum _ X.defectMass X.major,scale,b] at f
  have := (row r hr).2
  have : X.major r ≤ 1 := by unfold major; split <;> omega
  omega

#print axioms endpoint5221
end Config
end
end Sites827
