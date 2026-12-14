import GlobalBudget

/- Refinements of RadiusCross.lean (PeakDeficit, endRange, smallFine).
   The geometric input avoidPeaks is proved on paper in Centers.md. -/

namespace Sites827
open HullLoss827 LinkSlots Plane827 Lean.Grind
noncomputable section
open Classical
set_option maxHeartbeats 3000000
namespace PeakDeficit
open Graph37
variable (G : Graph)

theorem finishSharp (h x y c t : Int) (hn : 0 ≤ h) (xs : 14*h ≤ x) (xu : x ≤ 36*h)
    (yn : 0 ≤ y) (l : 0 ≤ x+y) (u : x+y ≤ 184)
    (cy : c ≤ y) (xc : x ≤ (h-1)*h+c)
    (s : 288*h+(-8)*x+19*y ≤ 2*t)
    (w : 288*h+(-8)*x+(19-h)*y+13*c ≤ 2*t)
    (one : h=1 → 288*h+(-8)*x+17*y+26*c ≤ 2*t) :
    19*(x+y) ≤ 2*t ∨ 11*(x+y)+538 ≤ 2*t := by
  have splitH : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 ∨ h=7 ∨ h=8 ∨ h=9 ∨
      h=10 ∨ h=11 ∨ h=12 ∨ h=13 := by omega
  rcases splitH with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst_vars <;> omega
theorem estimateSharp (e : V → Int) (lo : ∀ i, 0 ≤ G.d i) (hi : ∀ i, G.d i ≤ 36)
    (single : ∀ i, G.d i=1 → 43 ≤ 2*e i)
    (p : ∀ i, 14 ≤ G.d i → 4*(36-G.d i) ≤ e i)
    (q : ∀ i, G.d i < 14 → (32-G.d i)*G.d i ≤ 2*e i)
    (l : 0 ≤ sum G.d) (u : sum G.d ≤ 184) :
    19*sum G.d ≤ 2*sum e ∨ 11*sum G.d+538 ≤ 2*sum e := by
  have eq : sum G.d = sum (a G)+sum (b G) := by
    rw [← Graph37.plus]
    apply congrArg sum
    funext i; unfold a b; grind
  have z (i : V) := scalar _ _ _ _ (lo i) (hi i) (single i) (p i) (q i)
    (flowBounds G i).1 (flowBounds G i).2.2 (flowBounds G i).2.1
  rw [eq] at l u ⊢
  apply finishSharp (H G) _ _ (sum (outflow G))
  · exact nonneg _ (fun i => by rcases bit G i with h|h <;> omega)
  · rw [H,← Deficit.times]; exact sumLe _ _ (fun i => (z i).1)
  · rw [H,← Deficit.times]; exact sumLe _ _ (fun i => (z i).2.1)
  · exact nonneg _ (fun i => (z i).2.2.1)
  · exact l
  · exact u
  · exact sumLe _ _ (fun i => (flowBounds G i).2.1)
  · have t := sumLe _ _ (flowIn G)
    rw [Graph37.plus,Deficit.times] at t
    have same : sum (incoming G) = sum (outflow G) := (Graph37.swap (flow G)).symm
    rw [same] at t
    exact t
  · unfold H
    rw [← Deficit.times,← Deficit.times,← Deficit.times,← Deficit.times,← Graph37.plus,← Graph37.plus]
    exact sumLe _ _ (fun i => (z i).2.2.2.1)
  · change 288*sum (high G) + (-8)*sum (a G) + (19-H G)*sum (b G) +
      13*sum (outflow G) ≤ 2*sum e
    rw [← Deficit.times,← Deficit.times,← Deficit.times,← Deficit.times,← Deficit.times,← Graph37.plus,← Graph37.plus,← Graph37.plus]
    exact sumLe _ _ (fun i => (z i).2.2.2.2.1)
  · intro one
    unfold H
    rw [← Deficit.times,← Deficit.times,← Deficit.times,← Deficit.times,← Deficit.times,← Graph37.plus,← Graph37.plus,← Graph37.plus]
    exact sumLe _ _ (fun i => (z i).2.2.2.2.2 one)
end PeakDeficit
namespace Config
variable {K : Type} [Field K] [IsCharP K 0] (X : Config K)
theorem sharpGraph (r : K) (l : 1148 ≤ X.Q r) :
    let d := 1332-X.Q r
    19*d ≤ 2*X.net r ∨ 11*d+538 ≤ 2*X.net r := by
  dsimp only
  let f := fun a => ((X.requests a r).length:Int)
  let g := fun a => X.loss a r
  let q := fun a => X.q a r
  let e := fun a => 1*(1*g a+2*f a)+(-4)*q a
  have eq : X.net r = Graph37.sum e := by
    change X.net r = tot all (fun a => 1*(1*g a+2*f a)+(-4)*q a)
    rw [linearSum _ _ q,linearSum _ g f,net,tax,if_neg (by omega)]
    change 1*(1*X.G r+2*X.volume r+(-4)*X.Q r)+(-2)*0 = 1*(1*X.G r+2*X.volume r)+(-4)*X.Q r
    omega
  have qm (a : V) : X.q a r ≤ X.m a r := by
    have w := (bin (ns a) (X.degree a r) (fun i _ => X.cap a i r)).1
    have h := X.handshake a r
    unfold Config.q; unfold num at *; omega
  have z (i : V) := pointPeak _ _ (X.loss i r) _ (qm i) (by have := X.poolBound i r; unfold loss; omega) (X.limits i r).2.1 (X.limits i r).2.2.1
    (X.limits i r).2.2.2 (X.localLoss i r) (by omega) (X.requestBound i r)
  rw [eq,← X.deficitSum]
  apply PeakDeficit.estimateSharp
  · intro i; rw [X.missD]; have := (X.limits i r).2.2.1; omega
  · intro i; rw [X.missD]; have := (X.limits i r).2.1; omega
  · intro i; rw [X.missD]; unfold e g f q; have := (z i).1; omega
  · intro i; rw [X.missD]; unfold e g f q; have := (z i).2.1; omega
  · intro i; rw [X.missD]; unfold e g f q; have := (z i).2.2; omega
  · rw [X.deficitSum]; have := (X.curveExtra r).2.1; omega
  · rw [X.deficitSum]; omega

theorem rangeSharp (S H T A B C Z : Int) (J : Nat)
    (floorZ : 1800*B+(-1624)*C ≤ Z) (h : 0 ≤ H) (p : 0 ≤ A)
    (cost : 4568760+5*T+596*H+276*(J:Int) ≤ 896*S ∧
      4568760+5*Z ≤ 876*S+10*(8*B*H)-596*H-116*(J:Int))
    (bounds : Z ≤ T ∧ 4*T ≤ 5*Z+14*A ∧ 2*(2*S)+(-2664)*C ≤ 1*Z ∧
      2106000*B+(-1866240)*C+(-180)*(2*S) ≤ 1080*Z ∧
      4127760*B+1866240*C+(-4500)*(2*S)+6660*A ≤ 1080*Z)
    (light : 3116880*B + (-2340)*(2*S) + 6660*A ≤ 864*T) (band : 2106000*B+(-1866240)*C+(-180)*(2*S) ≤ 864*T) (sm : S ≤ 5220) (bc : C ≤ B) (lo : 5214 ≤ S) :
    B=8 ∧ C=8 ∧ Z ≤ 2226 := by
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

theorem smallSharp (r : K) (l : 1296 ≤ X.Q r) (u : X.Q r ≤ 1326) (ne : ¬X.exceptional r) :
    8*(1332-X.Q r)+92 ≤ X.extra r ∧ 176+(1332-X.Q r) ≤ X.extra r := by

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
  have single := X.singleCharge r (by omega)
  by_cases tiny : 1321 ≤ X.Q r
  · obtain ⟨b,e,k,f⟩ := X.oneStats r
    have := X.twiceSides r
    have := X.notFour r
    have := X.dichotomy r
    unfold exceptional at ne
    omega
  have p1 := X.floorPrice r 12 (fun a => (X.sharper a r (hi1 a)).1)
  by_cases h4 : X.fullAt r ≤ 27
  · omega
  have hi2 := X.allNear r 28 (by omega) (by decide)
  have p2 := X.floorPrice r 13 (fun a => (X.localFine a r (hi1 a)).2.1 (hi2 a))
  by_cases h5 : X.fullAt r ≤ 29
  · omega
  have hi3 := X.allNear r 30 (by omega) (by decide)
  have p3 := X.floorPrice r 14 (fun a => (X.dense a r (hi a)).2.1 (hi3 a))
  have p4 := X.flagPrice r 32 (fun a => (X.dense a r (hi a)).2.2.1 (hi3 a))
  by_cases h6 : X.fullAt r ≤ 30
  · omega
  have rg := X.regularCharge r (by omega)
  by_cases h7 : X.fullAt r ≤ 32
  · omega
  have hi4 := X.allNear r 33 (by omega) (by decide)
  have p5 := X.floorPrice r 16 (fun a => (X.localFine a r (hi1 a)).2.2.2 (hi4 a))
  omega

-- Both alternatives would supply 34 full sites.
def avoidPeaks : Prop :=
  ∀ r ∈ X.palette, (∃ i j : V, j ≠ i ∧ X.degree i r j ≠ 2) ∧ ¬ X.trianglePattern r

theorem upperSharp (geo : X.avoidPeaks) (r : K) (hr : r ∈ X.palette) :
    X.Q r ≤ 1326 ∧ ¬X.exceptional r := by
  obtain ⟨⟨i,j,n,v⟩,t⟩ := geo r hr
  have ne : X.Q r ≠ 1332 := fun e => v (X.fullSpoke (X.saturation r e i) j n)
  have := (X.curveExtra r).2.1
  have := X.belowFull r (by omega)
  have := X.twiceSides r
  exact ⟨by omega,fun e => t (X.pattern e)⟩

theorem rowSharp (geo : X.avoidPeaks) (r : K) (hr : r ∈ X.palette) :
    let d := 1332-X.Q r
    1800*X.major r + (-1624)*X.big r ≤ X.net r ∧
    (900 ≤ X.Q r → (184 < d → 1170 ≤ X.net r) ∧
      (d ≤ 184 → 11*d+220 ≤ 2*X.net r ∧
       (7*d+92 ≤ X.net r ∨ 11*d+538 ≤ 2*X.net r))) := by
  dsimp only
  obtain ⟨u,n⟩ := X.upperSharp geo r hr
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
  by_cases sm : X.Q r < 1296
  · omega
  have := X.smallSharp r (by omega) u n
  omega

theorem beyondPeak (geo : X.avoidPeaks) (bad : X.Counter) :
    5221 ≤ X.collisionCount := by
  apply Int.le_of_not_gt
  intro sm
  have bc (r : K) (_ : r ∈ X.palette) : X.big r ≤ X.major r := by
    unfold big major; split <;> split <;> omega
  have cost (r : K) (hr : r ∈ X.palette) := (X.rowSharp geo r hr).1
  have fl := mono X.palette _ _ cost
  rw [linearSum _ X.major X.big] at fl
  have h := (Shadow37.Cube.witnesses X.cube 4 X.layer).2.1
  obtain ⟨b,c,z⟩ := rangeSharp _ _ _ _ _ _ _ _ fl h X.minorPrice.1 (X.netDual bad)
    X.netTotals X.lightCost X.bandCost (by omega) (mono _ _ _ bc) (X.necessaryConcentration bad)
  have row (r : K) (hr : r ∈ X.palette) :
      11*X.defectMass r+220*X.major r ≤ 2*X.net r ∧
      (7*X.defectMass r+92*X.major r ≤ X.net r ∨
       11*X.defectMass r+538 ≤ 2*X.net r) := by
    have e := slackAt _ _ _ bc r hr
    rw [b,c] at e
    have v := slackAt _ _ _ cost r hr
    rw [linearSum _ X.major X.big,b,c] at v
    have y := X.rowSharp geo r hr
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
  by_cases allsmall : ∀ r ∈ X.palette, 7*X.defectMass r+92*X.major r ≤ X.net r
  · have f := mono _ _ _ allsmall
    rw [linearSum _ X.defectMass X.major,b] at f
    omega
  obtain ⟨r,hr,l⟩ := not_forall.mp allsmall |>.imp (by
    intro x h
    exact Classical.not_imp_iff_and_not.mp h)
  have f := slackAt X.palette (fun i => 11*X.defectMass i+220*X.major i)
    (fun i => 2*X.net i) (fun i hi => (row i hi).1) r hr
  rw [linearSum _ X.defectMass X.major,scale,b] at f
  have := (row r hr).2
  have : X.major r ≤ 1 := by unfold major; split <;> omega
  omega

theorem rainbow5220 (geo : X.avoidPeaks) (small : X.collisionCount ≤ 5220) :
    ∃ ys : List V, ys.Nodup ∧ ys.length=5 ∧ ¬X.witness ys := by
  apply Classical.byContradiction
  intro no
  have bad : X.Counter := by
    intro ys nd sz
    exact Classical.byContradiction (fun h => no ⟨ys,nd,sz,h⟩)
  have := X.beyondPeak geo bad
  omega

theorem deficitPeak (geo : X.avoidPeaks) (bad : X.Counter) : X.deficit ≤ 12202 := by
  have := X.beyondPeak geo bad
  have := X.deficitCount
  omega

theorem rainbowDeficitPeak (geo : X.avoidPeaks) (h : 12203 ≤ X.deficit) :
    ∃ ys : List V, ys.Nodup ∧ ys.length=5 ∧ ¬X.witness ys := by
  have := X.deficitCount
  exact X.rainbow5220 geo (by omega)

#print axioms deficitPeak
#print axioms rainbowDeficitPeak
#print axioms beyondPeak
#print axioms rainbow5220
end Config
end
end Sites827
