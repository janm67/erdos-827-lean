import Peak31

/- Refine the high-degree cost in BeyondPeak and sum the resulting bounds
   across the palette. The full-site cap is the geometric input. -/

namespace Sites827
open HullLoss827 LinkSlots Plane827 Lean.Grind
noncomputable section
open Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace PeakDeficit
open Graph37
variable (G : Graph)

theorem scalarFive (d h c e : Int) (lo : 0 ≤ d) (hi : d ≤ 36)
    (single : d=1 → 43 ≤ 2*e) (p : 14 ≤ d → 11*(36-d) ≤ 2*e) (q : d < 14 → (32-d)*d ≤ 2*e)
    (hc : 0 ≤ c) (ch : c ≤ h) (cd : c ≤ ((1:Int)-(if 14 ≤ d then (1:Int) else 0))*d) :
    let i : Int := if 14 ≤ d then 1 else 0
    14*i ≤ i*d ∧ i*d ≤ 36*i ∧ 0 ≤ (1-i)*d ∧
    396*i + (-11)*(i*d)+19*((1-i)*d) ≤ 2*e ∧
    396*i + (-11)*(i*d)+(19-h)*((1-i)*d)+13*c ≤ 2*e ∧
    (h=1 → 396*i + (-11)*(i*d)+17*((1-i)*d)+26*c ≤ 2*e) := by
  dsimp only
  split
  next => grind
  next =>
    have ll : c ≤ d := by split at cd <;> omega
    have u := Int.mul_nonneg (show 0 ≤ 13-d by omega) (show 0 ≤ d-c by omega)
    have v := Int.mul_nonneg (show 0 ≤ h-c by omega) lo
    have := Int.mul_nonneg (show 0 ≤ 13-d by omega) lo
    have spec : h=1 → 17*d+26*c ≤ 2*e := by
      intro one
      by_cases sm : d ≤ 1
      · have : d=0 ∨ d=1 := by omega
        grind
      have := Int.mul_nonneg (show 0 ≤ d-2 by omega) (show 0 ≤ 13-d by omega)
      grind
    grind

theorem finishFive (h x y c t : Int) (hn : 0 ≤ h) (xs : 14*h ≤ x) (xu : x ≤ 36*h)
    (yn : 0 ≤ y) (l : 0 ≤ x+y) (u : x+y ≤ 184)
    (cy : c ≤ y) (xc : x ≤ (h-1)*h+c)
    (s : 396*h+(-11)*x+19*y ≤ 2*t)
    (w : 396*h+(-11)*x+(19-h)*y+13*c ≤ 2*t)
    (one : h=1 → 396*h+(-11)*x+17*y+26*c ≤ 2*t) :
    19*(x+y) ≤ 2*t ∨ 19*(x+y)+1502 ≤ 4*t := by
  have splitH : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 ∨ h=7 ∨ h=8 ∨ h=9 ∨
      h=10 ∨ h=11 ∨ h=12 ∨ h=13 := by omega
  rcases splitH with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst_vars <;> omega
theorem estimateFive (e : V → Int) (lo : ∀ i, 0 ≤ G.d i) (hi : ∀ i, G.d i ≤ 36)
    (single : ∀ i, G.d i=1 → 43 ≤ 2*e i)
    (p : ∀ i, 14 ≤ G.d i → 11*(36-G.d i) ≤ 2*e i)
    (q : ∀ i, G.d i < 14 → (32-G.d i)*G.d i ≤ 2*e i)
    (l : 0 ≤ sum G.d) (u : sum G.d ≤ 184) :
    19*sum G.d ≤ 2*sum e ∨ 19*sum G.d+1502 ≤ 4*sum e := by
  have eq : sum G.d = sum (a G)+sum (b G) := by
    rw [← Graph37.plus]
    apply congrArg sum
    funext i; unfold a b; grind
  have z (i : V) := scalarFive _ _ _ _ (lo i) (hi i) (single i) (p i) (q i)
    (flowBounds G i).1 (flowBounds G i).2.2 (flowBounds G i).2.1
  rw [eq] at l u ⊢
  apply finishFive (H G) _ _ (sum (outflow G))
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
  · change 396*sum (high G) + (-11)*sum (a G) + (19-H G)*sum (b G) +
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
theorem graphFive (r : K) (l : 1148 ≤ X.Q r) :
    let d := 1332-X.Q r
    19*d ≤ 2*X.net r ∨ 19*d+1502 ≤ 4*X.net r := by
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
  apply PeakDeficit.estimateFive
  · intro i; rw [X.missD]; have := (X.limits i r).2.2.1; omega
  · intro i; rw [X.missD]; have := (X.limits i r).2.1; omega
  · intro i; rw [X.missD]; unfold e g f q; have := (z i).1; omega
  · intro i
    rw [X.missD]
    unfold e g f q
    intro hi
    have := X.localLoss i r
    have := X.requestBound i r
    have := (X.limits i r).2.2.2
    have := (X.limits i r).2.1
    by_cases sm : X.q i r ≤ 17
    · have := Int.mul_nonneg (X.limits i r).2.1 (show 0 ≤ 17-X.q i r by omega)
      have := show (0:Int) ≤ (X.requests i r).length by omega
      grind
    · have := Int.mul_nonneg (show 0 ≤ X.q i r-18 by omega) (show 0 ≤ 22-X.q i r by omega)
      grind
  · intro i; rw [X.missD]; unfold e g f q; have := (z i).2.2; omega
  · rw [X.deficitSum]; have := (X.curveExtra r).2.1; omega
  · rw [X.deficitSum]; omega

theorem rangeFive (S H T A B C Z : Int) (J : Nat)
    (floorZ : 1800*B+(-1620)*C ≤ Z) (h : 0 ≤ H) (p : 0 ≤ A)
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

def sixFlag (r : K) : Int := if X.sixSingles r then 1 else 0

theorem flagValues (r : K) : X.sixFlag r = 0 ∨
    (X.sixFlag r = 1 ∧ X.Q r = 1320) := by
  have := X.twiceSides r
  unfold sixFlag sixSingles
  split <;> omega

omit [IsCharP K 0] in
theorem chargeLine (r : K) (m c : Int)
    (line : ∀ a, m*(36-X.q a r) + c*(1-X.fullFlag a r) ≤ X.excess a r) :
    m*(1332-X.Q r) + c*(37-X.fullAt r) ≤ X.extra r := by
  have t := sumFloor (fun a => m*X.q a r+c*X.fullFlag a r) (fun a => X.excess a r)
    1 (m*36+c) (by intro a; have := line a; grind)
  rw [linearSum _ (fun a => X.q a r) (fun a => X.fullFlag a r)] at t
  change 37*(m*36+c)-1*(m*X.Q r+c*X.fullAt r) ≤ X.extra r at t
  grind

theorem localCurve (a : V) (r : K) :
    let d := 36-X.q a r
    (34-d)*d ≤ 2*X.excess a r := by
  have := X.localLoss a r
  have := X.requestBound a r
  have := (X.limits a r).2.2.2
  dsimp only
  unfold excess
  grind

theorem smallFive (r : K) (l : 1272 ≤ X.Q r) (cap : X.fullAt r ≤ 31) :
    let d := 1332-X.Q r
    180 + d ≤ X.extra r ∧ 9*d+89-5*X.sixFlag r ≤ X.extra r ∧
    23*d+690-198*X.sixFlag r ≤ 4*X.extra r := by
  dsimp only
  have u := (X.curveExtra r).2.1
  have fl := X.flagValues r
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
  have short := X.chargeLine r (-40) 110 (by
    intro a
    have := (X.dense a r (hi a)).2.2
    have := (X.limits a r).2.2.1
    have := (X.residue a r).1
    unfold fullFlag
    split <;> omega)
  have line (m : Int) (hm : 9 ≤ m) (hm' : m ≤ 11) (c : 4+2*m ≤ X.fullAt r) :
      m*(1332-X.Q r)+(32-2*m)*(37-X.fullAt r) ≤ X.extra r := by
    apply X.chargeLine
    intro a
    have hi' := X.allNear r (4+2*m) c (by omega) a
    have := X.localCurve a r
    have := (X.limits a r).2.2.1
    have := (X.residue a r).1
    have := (X.dense a r (hi a)).2.2.2
    unfold fullFlag
    split
    · grind
    · by_cases y : X.q a r = 35
      · grind
      have := Int.mul_nonneg (show 0 ≤ 36-X.q a r-2 by omega) (show 0 ≤ X.q a r-4-2*m by omega)
      grind
  have p := line 9 (by decide) (by decide) (by omega)
  by_cases h3 : X.fullAt r ≤ 25
  · omega
  have p1 := line 11 (by decide) (by decide) (by omega)
  have single := X.singleCharge r (by omega)
  obtain ⟨cb,ce,ck,cf⟩ := X.oneStats r
  have parity := X.twiceSides r
  by_cases h4 : X.fullAt r ≤ 29
  · omega
  have p2 := X.sevenCharge r (by omega)
  by_cases h5 : X.fullAt r ≤ 30
  · omega
  have p3 := X.regularCharge r (by omega)
  by_cases narrow : 1316 ≤ X.Q r ∧ X.Q r ≤ 1320
  · have cases : X.Q r = 1316 ∨ X.Q r = 1318 ∨ X.Q r = 1320 := by omega
    unfold sixFlag sixSingles
    rcases cases with c|c|c <;> split <;> omega
  omega

theorem rowFive (r : K)
    (cap : X.fullAt r ≤ 31) :
    let d := 1332-X.Q r
    1800*X.major r + (-1620)*X.big r ≤ X.net r ∧
    (900 ≤ X.Q r → (184 < d → 1170 ≤ X.net r) ∧
      (d ≤ 184 → 19*d+690-198*X.sixFlag r ≤ 4*X.net r ∧
       (8*d+89-5*X.sixFlag r ≤ X.net r ∨ 19*d+1502 ≤ 4*X.net r))) := by
  dsimp only
  have fl := X.flagValues r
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
  have g := X.graphFive r (by omega)
  by_cases sm : X.Q r < 1272
  · omega
  have := X.smallFive r (by omega) cap
  omega

theorem finalCostFive (D Z E u v : Int)
    (floorD : 214 ≤ D) (capZ : Z ≤ 2401)
    (total : 19*D+690*8+v ≤ 4*Z+198*E+u) (extra : u+812 ≤ v) :
    5 ≤ E := by omega

/-- At the endpoint, five or more distinct palette entries have six single sides. -/
theorem fiveRadii (cap : ∀ r ∈ X.palette, X.fullAt r ≤ 31)
    (bad : X.Counter) (sm : X.collisionCount ≤ 5221) :
    5 ≤ tot X.palette X.sixFlag := by
  have bc (r : K) (_ : r ∈ X.palette) : X.big r ≤ X.major r := by
    unfold big major; split <;> split <;> omega
  have cost (r : K) (hr : r ∈ X.palette) := (X.rowFive r (cap r hr)).1
  have fl := mono X.palette _ _ cost
  rw [linearSum _ X.major X.big] at fl
  have h := (Shadow37.Cube.witnesses X.cube 4 X.layer).2.1
  obtain ⟨b,c,z⟩ := rangeFive _ _ _ _ _ _ _ _ fl h X.minorPrice.1 (X.netDual bad)
    X.netTotals X.lightCost X.bandCost (by omega) (mono _ _ _ bc) (X.necessaryConcentration bad)
  let f := fun r => 19*X.defectMass r+690*X.major r
  let g := fun r => 8*X.defectMass r+89*X.major r
  have row (r : K) (hr : r ∈ X.palette) :
      f r ≤ 4*X.net r+198*X.sixFlag r ∧
      (g r ≤ 1*X.net r+5*X.sixFlag r ∨ f r+812 ≤ 4*X.net r+198*X.sixFlag r) := by
    have e := slackAt _ _ _ bc r hr
    rw [b,c] at e
    have v := slackAt _ _ _ cost r hr
    rw [linearSum _ X.major X.big,b,c] at v
    have y := X.rowFive r (cap r hr)
    have ff := X.flagValues r
    unfold f g defectMass minor major big at *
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
  by_cases allsmall : ∀ r ∈ X.palette, g r ≤ 1*X.net r+5*X.sixFlag r
  · have total := mono _ _ _ allsmall
    unfold g at total
    rw [linearSum _ X.defectMass X.major,linearSum _ X.net X.sixFlag,b] at total
    omega
  obtain ⟨r,hr,l⟩ := not_forall.mp allsmall |>.imp (by
    intro x h
    exact Classical.not_imp_iff_and_not.mp h)
  have total := slackAt X.palette f (fun i => 4*X.net i+198*X.sixFlag i)
    (fun i hi => (row i hi).1) r hr
  have extra := (row r hr).2.resolve_left l
  unfold f at total extra
  rw [linearSum _ X.defectMass X.major,linearSum _ X.net X.sixFlag,b] at total
  exact finalCostFive _ _ _ _ _ (by omega) z total extra

theorem fiveDistinct (cap : ∀ r ∈ X.palette, X.fullAt r ≤ 31)
    (bad : X.Counter) (sm : X.collisionCount ≤ 5221) :
    ∃ rs : List K, rs.Nodup ∧ 5 ≤ rs.length ∧ ∀ r ∈ rs, r ∈ X.palette ∧ X.sixSingles r := by
  refine ⟨X.palette.filter (testP X.sixSingles), (X.paletteSpec 0 0 0).1.filter _, ?_, ?_⟩
  · have b := X.fiveRadii cap bad sm
    have e : num X.palette X.sixSingles = tot X.palette X.sixFlag := numTot _ _
    unfold num at e
    unfold testP
    omega
  · intro r hr
    exact ⟨(List.mem_filter.mp hr).1, of_decide_eq_true (List.mem_filter.mp hr).2⟩

omit [IsCharP K 0] in
theorem commonCount (rs : List K) (sz : rs.length = 5)
    (good : ∀ r ∈ rs, X.fullAt r = 31) :
    7 ≤ num all (fun a => ∀ r ∈ rs, X.q a r = 36) := by
  let common := fun a => if (∀ r ∈ rs, X.q a r = 36) then (1:Int) else 0
  have const (n : Int) : tot rs (fun _ => n) = 5*n := by
    have e (ys : List K) : tot ys (fun _ => n) = ys.length*n := by
      induction ys with
      | nil => simp [tot]
      | cons a ys ih => simp only [tot,List.map_cons,List.sum_cons,List.length_cons] at *; grind
    rw [e,sz]; simp
  have row (a : V) :
      1*tot rs (X.fullFlag a)+(-1)*common a ≤ 4 := by
    have b (r : K) : X.fullFlag a r ≤ 1 := by unfold fullFlag; split <;> omega
    unfold common
    split
    · have h := boundedSum rs (X.fullFlag a) 1 b
      omega
    next h =>
      obtain ⟨r, hr, nq⟩ := (not_forall.mp h).imp (fun _ t => Classical.not_imp_iff_and_not.mp t)
      have t := slackAt rs (X.fullFlag a) (fun _ => 1) (fun i _ => b i) r hr
      rw [const,fullFlag,if_neg nq] at t
      omega
  have h := boundedSum all _ 4 row
  rw [linearSum _ (fun a => tot rs (X.fullFlag a)) common,exchange all rs X.fullFlag,
    show all.length=37 from List.length_finRange] at h
  have e : tot rs X.fullAt = 5*31 := by
    rw [← const]
    exact Fan.equalSum rs _ _ good
  unfold fullAt at e
  rw [e] at h
  rw [numTot]
  apply Int.le_trans (b := tot all common) _
  · apply mono
    intro i _
    unfold common
    split <;> omega
  omega

/-- Five distinct radii sharing at least seven full sites. -/
theorem sevenCommon (cap : ∀ r ∈ X.palette, X.fullAt r ≤ 31)
    (bad : X.Counter) (sm : X.collisionCount ≤ 5221) :
    ∃ rs : List K, rs.Nodup ∧ rs.length = 5 ∧
      (∀ r ∈ rs, r ∈ X.palette ∧ X.sixSingles r) ∧
      7 ≤ num all (fun a => ∀ r ∈ rs, X.q a r = 36) := by
  obtain ⟨rs,nd,sz,good⟩ := X.fiveDistinct cap bad sm
  have len : (rs.take 5).length = 5 := by rw [List.length_take]; omega
  have mem := fun r (hr : r ∈ rs.take 5) => good r (List.mem_of_mem_take hr)
  exact ⟨rs.take 5,nd.take,len,mem,X.commonCount _ len (fun r hr => (mem r hr).2.1)⟩

#print axioms sevenCommon
end Config
end
end Sites827
