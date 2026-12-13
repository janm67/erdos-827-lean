import RadiusCross

/-! Local shared-edge collisions and disjoint packings for Erdos 827.
The argument of IndependentStudy only needs uniqueness of completion
when both endpoints of the side also belong to the subset. Localizing
this condition permits recursion after deleting all four sites. -/
namespace Sites827.Rect
open Plane827 HullLoss827 Lean.Grind
noncomputable section
open Classical
set_option maxHeartbeats 1400000
variable {K : Type} [Field K] [IsCharP K 0]
namespace Internal
open IndependentStudy
def Covered (S : Config K) (xs : List V) :=
  ∀ ys : List V, ys ⊆ xs → ys.Nodup → ys.length = 5 → S.witness ys

omit [IsCharP K 0] in
theorem uniqueThird (S : Config K) {xs : List V} (ind : ¬ S.bad xs)
    {a b c e : V} {r : K} (ma : a ∈ xs) (mb : b ∈ xs) (mc : c ∈ xs) (me : e ∈ xs)
    (u : S.tri a b c r) (v : S.tri a b e r) : c=e := by
  apply Classical.byContradiction
  intro ne
  exact ind ⟨a,b,c,e,r,⟨ma,mb,mc⟩,me,ne,u,v⟩

theorem onlyVertex (S : Config K) {xs : List V} (bad : Covered S xs) (ind : ¬ S.bad xs)
    {ys : List V} (sub : ys ⊆ xs) (n : ys.Nodup) (l : ys.length=5) :
    ∃ a b c d e r, S.free ys a b c d e r := by
  have no : ¬S.bad ys := by
    rintro ⟨a,b,c,e,r,m,h,ne,u,v⟩
    exact ne (uniqueThird S ind (sub m.1) (sub m.2.1) (sub m.2.2) (sub h) u v)
  obtain ⟨a,b,c,d,e,r,h,_⟩ := S.coverage l (bad ys sub n l) no
  exact ⟨a,b,c,d,e,r,h⟩
theorem sameSupport (S : Config K) {xs ys us zs : List V} (ind : ¬ S.bad xs)
    (a : ys ⊆ xs) (b : us ⊆ xs) (x : Inc S ys zs) (y : Inc S us zs) : us ⊆ ys := by
  obtain ⟨i,j,k,l,m,r,rfl,h,t,u⟩ := x
  obtain ⟨v,w,p,q,o,s,e,g,z,f⟩ := y
  simp at e
  obtain ⟨rfl,rfl,rfl,rfl⟩ := e
  have eq := ((S.spec _ _ _ _).mp t).2.symm.trans ((S.spec _ _ _ _).mp z).2
  subst s
  have w := uniqueThird S ind (a ((h i).mpr (by simp))) (a ((h l).mpr (by simp))) (a ((h m).mpr (by simp))) (b ((g o).mpr (by simp))) u f
  subst o
  exact fun i x => (h i).mpr ((g i).mp x)
theorem hitCap (S : Config K) (xs zs : List V) (n : xs.Nodup) (ind : ¬ S.bad xs) :
    hits S xs zs ≤ 120 := by
  let ts := (draws 5 xs).filter (testP (fun ys => Inc S ys zs))
  change (ts.length:Int) ≤ 120
  have info (ys : List V) (m : ys ∈ ts) :
      (ys.length=5 ∧ ys.Nodup ∧ ys ⊆ xs) ∧ Inc S ys zs := by
    simpa only [ts,List.mem_filter,testP,decide_eq_true_eq,drawMem _ _ _ n] using m
  by_cases e : ts=[]
  · simp [e]
  obtain ⟨ys,m⟩ := List.exists_mem_of_ne_nil _ e
  obtain ⟨⟨l,d,a⟩,x⟩ := info ys m
  have sub : ts ⊆ draws 5 ys := by
    intro us v
    obtain ⟨⟨k,g,b⟩,y⟩ := info us v
    exact (drawMem _ _ _ d).mpr ⟨k,g,sameSupport S ind a b x y⟩
  have nd : ts.Nodup := (drawND _ xs n).filter _
  have := nd.length_le_of_subset sub
  rw [drawLen,l] at this
  change ts.length ≤ 120 at this
  omega

theorem countLower (S : Config K) (xs : List V) (bad : Covered S xs)
    (n : xs.Nodup) (ind : ¬ S.bad xs) :
    (fall 5 xs.length:Int)*8 ≤ tot (draws 4 xs) (hits S xs) := by
  rw [← drawLen,← fixedTot]
  let f := fun ys zs => if Inc S ys zs then (1:Int) else 0
  have h : tot (draws 4 xs) (hits S xs) =
      tot (draws 5 xs) (fun ys => tot (draws 4 xs) (f ys)) := by
    rw [exchange]
    apply Fan.equalSum
    intro zs _
    exact numTot _ _
  rw [h]
  apply mono
  intro ys m
  obtain ⟨l,nd,sub⟩ := (drawMem _ _ _ n).mp m
  obtain ⟨a,b,c,d,e,r,u⟩ := onlyVertex S bad ind sub nd l
  have bound := (eightND u.1).length_le_of_subset (eightInc S n sub u)
  change 8 ≤ (num (draws 4 xs) (Inc S ys)).toNat at bound
  change 8 ≤ tot (draws 4 xs) (fun zs => if Inc S ys zs then (1:Int) else 0)
  rw [← numTot]
  omega

theorem countUpper (S : Config K) (xs : List V) (n : xs.Nodup) (ind : ¬ S.bad xs) :
    tot (draws 4 xs) (hits S xs) ≤ (fall 4 xs.length:Int)*120 := by
  rw [← drawLen,← fixedTot]
  exact mono _ _ _ (fun zs _ => hitCap S xs zs n ind)

theorem independent19 (S : Config K) (xs : List V) (bad : Covered S xs)
    (n : xs.Nodup) (ind : ¬ S.bad xs) : xs.length ≤ 19 := by
  have bound := Int.le_trans (countLower S xs bad n ind) (countUpper S xs n ind)
  have size := n.length_le_of_subset (show xs ⊆ all from fun _ _ => List.mem_finRange _)
  change xs.length ≤ 37 at size
  have check : ∀ i : Fin 38, (fall 5 i.val:Int)*8 ≤ (fall 4 i.val:Int)*120 → i.val ≤ 19 := by decide
  exact check ⟨xs.length,by omega⟩ bound

theorem fullHits (S : Config K) (xs : List V) (bad : Covered S xs)
    (n : xs.Nodup) (ind : ¬ S.bad xs) (l : xs.length=19)
    (zs : List V) (m : zs ∈ draws 4 xs) : hits S xs zs=120 := by
  let ts := (draws 4 xs).erase zs
  have t := Config.permSum _ _ (hits S xs) (List.perm_cons_erase m)
  change _ = hits S xs zs + tot ts (hits S xs) at t
  have h := countLower S xs bad n ind
  rw [l,t] at h
  have u := mono ts (hits S xs) (fun _ => 120) (fun p _ => hitCap S xs p n ind)
  have len : ts.length=fall 4 19-1 := by unfold ts; rw [List.length_erase_of_mem m,drawLen,l]
  rw [fixedTot,len] at u
  have := hitCap S xs zs n ind
  simp only [fall] at h u
  omega

theorem extend19 (S : Config K) {xs : List V} (bad : Covered S xs)
    (n : xs.Nodup) (ind : ¬ S.bad xs) (l : xs.length=19)
    {a b c d : V} {r : K} (sub : [a,b,c,d] ⊆ xs) (nd : [a,b,c,d].Nodup)
    (h : S.tri a b c r) : ∃ e ∈ xs, e ∉ [a,b,c,d] ∧ S.tri a d e r := by
  have f := fullHits S xs bad n ind l [a,b,c,d] ((drawMem _ _ _ n).mpr ⟨rfl,nd,sub⟩)
  let ts := (draws 5 xs).filter (testP (fun ys => Inc S ys [a,b,c,d]))
  change (ts.length:Int)=120 at f
  obtain ⟨ys,m⟩ := List.exists_mem_of_length_pos (show 0 < ts.length by omega)
  simp only [ts,List.mem_filter,testP,decide_eq_true_eq,drawMem _ _ _ n] at m
  obtain ⟨⟨len,ny,y⟩,i,j,k,p,e,s,eq,g,u,v⟩ := m
  simp at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  have t := ((S.spec _ _ _ _).mp h).2.symm.trans ((S.spec _ _ _ _).mp u).2
  subst s
  refine ⟨e,y ((g e).mpr (by simp)),?_,v⟩
  intro z
  have w : ys ⊆ [a,b,c,d] := by
    intro x q
    have := (g x).mp q
    simp at this z ⊢
    grind
  have := ny.length_le_of_subset w
  simp [len] at this

theorem system19 (S : Config K) {xs : List V} (bad : Covered S xs)
    (n : xs.Nodup) (ind : ¬ S.bad xs) (l : xs.length=19)
    {a b c : V} {r : K} (ma : a ∈ xs) (mb : b ∈ xs) (mc : c ∈ xs)
    (h : S.tri a b c r) : TripleSystem S xs r := by
  have star (u v w : V) (mu : u ∈ xs) (mv : v ∈ xs) (mw : w ∈ xs)
      (z : S.tri u v w r) (d : V) (md : d ∈ xs) (ne : u≠d) :
      ∃ e ∈ xs, S.tri u d e r := by
    by_cases p : d=v
    · subst d; exact ⟨w,mw,z⟩
    by_cases q : d=w
    · subst d; exact ⟨v,mv,swapEdge z⟩
    have g := ((S.spec _ _ _ _).mp z).1
    have sub : [u,v,w,d] ⊆ xs := by intro i m; simp at m; grind
    have nd : [u,v,w,d].Nodup := by unfold Config.good at g; simp; grind
    obtain ⟨e,m,_,t⟩ := extend19 S bad n ind l sub nd z
    exact ⟨e,m,t⟩
  intro i mi j mj ij
  have through : ∃ k ∈ xs, S.tri i j k r := by
    by_cases e : a=i
    · subst i; exact star a b c ma mb mc h j mj ij
    obtain ⟨t,mt,x⟩ := star a b c ma mb mc h i mi e
    exact star i t a mi mt ma (S.rotate x) j mj ij
  obtain ⟨k,mk,u⟩ := through
  exact ⟨k,mk,u,fun t mt v => uniqueThird S ind mi mj mt mk v u⟩

theorem palette19 (S : Config K) (xs : List V) (bad : Covered S xs)
    (n : xs.Nodup) (ind : ¬ S.bad xs) (l : xs.length=19) :
    ∃ rs : List K, rs.Nodup ∧ rs.length=17 ∧
      (∀ r ∈ rs, TripleSystem S xs r) ∧
      ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, ∀ r, S.tri a b c r → r ∈ rs := by
  obtain ⟨a,ma⟩ := List.exists_mem_of_length_pos (show 0<xs.length by omega)
  have la := List.length_erase_of_mem ma
  obtain ⟨b,mb⟩ := List.exists_mem_of_length_pos (show 0<(xs.erase a).length by omega)
  have ⟨ba,bx⟩ := n.mem_erase_iff.mp mb
  let ys := (xs.erase a).erase b
  have mem (c : V) : c ∈ ys ↔ c≠b ∧ c≠a ∧ c ∈ xs := by
    rw [show ys=(xs.erase a).erase b from rfl,(n.erase a).mem_erase_iff,n.mem_erase_iff]
  have atC (c : V) (m : c ∈ ys) : S.tri a b c (S.rad a b c) := by
    obtain ⟨u,v,_⟩ := (mem c).mp m
    exact (S.spec _ _ _ _).mpr ⟨⟨ba.symm,v.symm,u.symm⟩,rfl⟩
  refine ⟨ys.map (S.rad a b),?_,?_,?_,?_⟩
  · rw [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ ((n.erase a).erase b)
    intro c d u v ne e
    have z := atC c u
    rw [e] at z
    exact ne (uniqueThird S ind ma bx ((mem c).mp u).2.2 ((mem d).mp v).2.2 z (atC d v))
  · rw [List.length_map]; unfold ys; rw [List.length_erase_of_mem mb]; omega
  · intro r m
    obtain ⟨c,u,rfl⟩ := List.mem_map.mp m
    exact system19 S bad n ind l ma bx ((mem c).mp u).2.2 (atC c u)
  · intro i mi j mj k mk r h
    obtain ⟨c,mc,z,_⟩ := system19 S bad n ind l mi mj mk h a ma b bx ba.symm
    obtain ⟨g,e⟩ := (S.spec _ _ _ _).mp z
    exact List.mem_map.mpr ⟨c,(mem c).mpr ⟨g.2.2.symm,g.2.1.symm,mc⟩,e⟩


variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem internal19 (S : Config K) {xs : List V} (bad : Covered S xs) (n : xs.Nodup)
    (l : 19 ≤ xs.length) : S.bad xs := by
  apply Classical.byContradiction
  intro ind
  have h := independent19 S xs bad n ind
  obtain ⟨ts,_,len,p,q⟩ := palette19 S xs bad n ind (by omega)
  obtain ⟨r,m,t⟩ := Apex.maxIn ts (by intro e; simp [e] at len)
  exact Apex.noMaximumSystem S (p r m) (fun i a j b k c u z => t u (q i a j b k c u z)) n (by omega)

theorem pack (S : Config K) (k : Nat) (xs : List V) (h : Covered S xs)
    (n : xs.Nodup) (l : 15 + 4*k ≤ xs.length) :
    ∃ qs : List (List V), qs.length = k ∧ qs.flatten.Nodup ∧ qs.flatten ⊆ xs ∧
      ∀ q ∈ qs, q.length = 4 ∧ S.bad q := by
  induction k generalizing xs with
  | zero => exact ⟨[], by simp⟩
  | succ k ih =>
    obtain ⟨a,b,c,e,r,⟨ma,mb,mc⟩,me,ce,u,v⟩ := internal19 S h n (by omega)
    have g := ((S.spec _ _ _ _).mp u).1
    have j := ((S.spec _ _ _ _).mp v).1
    unfold Config.good at g j
    let q := [a,b,c,e]
    have nd : q.Nodup := by simp [q]; grind
    have sub : q ⊆ xs := by intro i m; simp [q] at m; grind
    let ys := xs.filter (fun i => decide (i ∉ q))
    have incl : ys ⊆ xs := fun _ m => (List.mem_filter.mp m).1
    have len : 15 + 4*k ≤ ys.length := by
      have t := filteredLen xs (fun i => decide (i ∈ q))
      have z : xs.filter (fun i => decide (i ∈ q)) ⊆ q :=
        fun i m => of_decide_eq_true (List.mem_filter.mp m).2
      have w := List.Nodup.length_le_of_subset (n.filter _) z
      change _ ≤ 4 at w
      simp only [ys, decide_not] at *
      omega
    obtain ⟨ps,lp,np,sp,wp⟩ := ih ys (fun y s => h y (s.trans incl)) (n.filter _) len
    refine ⟨q::ps, by simp [lp], ?_, ?_, ?_⟩
    · rw [List.flatten_cons,List.nodup_append]
      exact ⟨nd,np,fun i m j p e => (_root_.of_decide_eq_true (List.mem_filter.mp (sp p)).2) (e ▸ m)⟩
    · rw [List.flatten_cons]
      exact List.append_subset.mpr ⟨sub,sp.trans incl⟩
    · intro p m
      rcases List.mem_cons.mp m with rfl|t
      · exact ⟨rfl,a,b,c,e,r,by simp [Config.contained,q],by simp [q],ce,u,v⟩
      exact wp p t

theorem fiveAway (S : Config K) (bad : S.Counter) (a b : V) :
    ∃ qs : List (List V), qs.length = 5 ∧ qs.flatten.Nodup ∧
      qs.flatten ⊆ ((all.erase a).erase b) ∧ ∀ q ∈ qs, q.length = 4 ∧ S.bad q := by
  apply pack S 5 _ (fun ys _ => bad ys) (((List.nodup_finRange _).erase a).erase b)
  by_cases m : b ∈ (List.finRange 37).erase a
  · rw [List.length_erase_of_mem m,List.length_erase_of_mem (List.mem_finRange a),List.length_finRange]
    decide
  · rw [List.erase_of_not_mem m,List.length_erase_of_mem (List.mem_finRange a),List.length_finRange]
    decide

#print axioms fiveAway
#print axioms internal19
#print axioms pack
end Internal
end
end Sites827.Rect
