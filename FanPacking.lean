import Internal

/-! Ordered collision packings for the three marked radii of Erdos 827.
All radius parameters use the squared-radius convention of Config. -/
namespace Sites827.Rect.Internal
open Plane827 HullLoss827 Lean.Grind
noncomputable section
open Classical
variable {K : Type} [Field K] [IsCharP K 0] (S : Config K)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

def Block (q : List V) := q.length = 4 ∧ q.Nodup ∧ S.bad q

theorem pick (bad : S.Counter) (avoid : List V) (budget : avoid.length ≤ 18) :
    ∃ q, Block S q ∧ ∀ x ∈ q, x ∉ avoid := by
  let ys := all.filter (fun i => decide (i ∉ avoid))
  have n : all.Nodup := List.nodup_finRange _
  have ny : ys.Nodup := n.filter _
  have len : 19 ≤ ys.length := by
    have t := filteredLen (α := V) all (fun i => decide (i ∈ avoid))
    have z : all.filter (fun i => decide (i ∈ avoid)) ⊆ avoid :=
      fun i m => of_decide_eq_true (List.mem_filter.mp m).2
    have w := List.Nodup.length_le_of_subset (n.filter _) z
    have size : all.length = 37 := by simp [all]
    rw [size] at t
    simp only [ys, decide_not]
    omega
  obtain ⟨a,b,c,e,r,⟨ma,mb,mc⟩,me,ce,u,v⟩ := internal19 S (fun y _ => bad y) ny len
  have g := ((S.spec _ _ _ _).mp u).1
  have j := ((S.spec _ _ _ _).mp v).1
  unfold Config.good at g j
  refine ⟨[a,b,c,e],⟨rfl,by simp; grind,a,b,c,e,r,by simp [Config.contained],
    by simp,ce,u,v⟩,?_⟩
  intro i m
  have h : i ∈ ys := by simp at m; grind
  exact of_decide_eq_true (List.mem_filter.mp h).2

def spokes (a b c : V) (r : K) := S.complete a b r ++ S.complete a c r

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem bound (a b : V) (r : K) : (S.complete a b r).length ≤ 2 := by
  have := S.cardinal a b r
  have := S.cap a b r
  omega

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem four (a b c : V) (r : K) : (spokes S a b c r).length ≤ 4 := by
  unfold spokes
  rw [List.length_append]
  have := bound S a b r
  have := bound S a c r
  omega

set_option maxHeartbeats 1500000 in
/-- The order of the three radii is arbitrary. The first is protected longest.
The first block also misses the three fibers of the base triangle. -/
theorem protectedFive (bad : S.Counter) (a b c : V) (r s t u : K)
    (base : S.tri a b c u) :
    ∃ p q w y z : List V,
      Block S p ∧ Block S q ∧ Block S w ∧ Block S y ∧ Block S z ∧
      (z ++ (y ++ (w ++ (q ++ (p ++ [b,c]))))).Nodup ∧
      (∀ i ∈ p, i ≠ a ∧ ¬ S.tri a b i u ∧ ¬ S.tri a c i u ∧ ¬ S.tri b c i u) ∧
      (∀ i ∈ y ++ (w ++ (q ++ p)), i ∉ spokes S a b c r) ∧
      (∀ i ∈ w ++ (q ++ p), i ∉ spokes S a b c s) ∧
      (∀ i ∈ q ++ p, i ∉ spokes S a b c t) := by
  let R := spokes S a b c r
  let T := spokes S a b c t
  let U := spokes S a b c s
  let B := S.complete a b u ++ S.complete a c u ++ S.complete b c u
  have br : R.length ≤ 4 := four S a b c r
  have bt : T.length ≤ 4 := four S a b c t
  have bs : U.length ≤ 4 := four S a b c s
  have bb : B.length ≤ 6 := by
    simp only [B,List.length_append]
    have := bound S a b u
    have := bound S a c u
    have := bound S b c u
    omega
  have ma : a ∈ B := List.mem_append_right _ ((S.belongs ..).mpr (S.rotate base))
  have mb : b ∈ B := List.mem_append_left _ (List.mem_append_right _
    ((S.belongs ..).mpr (swapEdge base)))
  have mc : c ∈ B := List.mem_append_left _ (List.mem_append_left _ ((S.belongs ..).mpr base))
  obtain ⟨p,hp,np⟩ := pick S bad (B ++ R ++ U ++ T) (by simp only [List.length_append]; omega)
  have lp := hp.1
  obtain ⟨q,hq,nq⟩ := pick S bad ((p ++ [b,c]) ++ R ++ U ++ T)
    (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)
  have lq := hq.1
  obtain ⟨w,hw,nw⟩ := pick S bad ((q ++ (p ++ [b,c])) ++ R ++ U)
    (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)
  have lw := hw.1
  obtain ⟨y,hy,ny⟩ := pick S bad ((w ++ (q ++ (p ++ [b,c]))) ++ R)
    (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)
  have ly := hy.1
  obtain ⟨z,hz,nz⟩ := pick S bad (y ++ (w ++ (q ++ (p ++ [b,c]))))
    (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)
  have join (x l : List V) (hx : Block S x) (hl : l.Nodup)
      (avoid : ∀ i ∈ x, i ∉ l) : (x ++ l).Nodup :=
    List.nodup_append.mpr ⟨hx.2.1,hl,fun i m j n e => avoid i m (e.symm ▸ n)⟩
  have bc := ((S.spec _ _ _ _).mp base).1.2.2
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at nq nw ny
  change ∀ i ∈ p, i ∉ B ++ R ++ U ++ T at np
  have np' (i : V) (m : i ∈ p) : ((i ∉ B ∧ i ∉ R) ∧ i ∉ U) ∧ i ∉ T := by
    simpa only [List.mem_append,_root_.not_or] using np i m
  refine ⟨p,q,w,y,z,hp,hq,hw,hy,hz,?_,?_,?_,?_,?_⟩
  · apply join z _ hz _ nz
    apply join y _ hy
    · apply join w _ hw
      · apply join q _ hq
        · apply join p _ hp (by simp [bc])
          intro i m h
          apply (np' i m).1.1.1
          simp at h
          rcases h with rfl | rfl <;> assumption
        · intro i m
          simpa only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,_root_.not_or] using (nq i m).1.1.1
      · intro i m
        simpa only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,_root_.not_or] using (nw i m).1.1
    · intro i m
      simpa only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,_root_.not_or] using (ny i m).1
  · intro i m
    have no := (np' i m).1.1.1
    have ne : i ≠ a := fun e => no (e.symm ▸ ma)
    simp only [B,List.mem_append,S.belongs,_root_.not_or] at no
    exact ⟨ne,no.1.1,no.1.2,no.2⟩
  · intro i m
    simp only [List.mem_append] at m
    rcases m with h|h|h|h
    · exact (ny i h).2
    · exact (nw i h).1.2
    · exact (nq i h).1.1.2
    exact (np' i h).1.1.2
  · intro i m
    simp only [List.mem_append] at m
    rcases m with h|h|h
    · exact (nw i h).2
    · exact (nq i h).1.2
    exact (np' i h).1.2
  · intro i m
    rcases List.mem_append.mp m with h|h
    · exact (nq i h).2
    exact (np' i h).2

section
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

def freeEdge (a : V) (r : K) (xs : List V) :=
  ∃ i j, i ∉ xs ∧ j ∉ xs ∧ S.tri a i j r

def stars (a : V) (r : K) (xs : List V) :=
  xs.flatMap (fun i => (S.complete a i r).map (norm i))

def doubles (a : V) (r : K) (xs : List V) :=
  xs.filter (fun i => decide (S.degree a r i = 2))

theorem starSize (a : V) (r : K) (xs : List V) :
    (stars S a r xs).length ≤ xs.length + (doubles S a r xs).length := by
  unfold stars doubles
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,List.filter_cons]
    have := S.cardinal a i r
    have := S.cap a i r
    split <;> simp only [decide_eq_true_eq,List.length_cons] at * <;> omega

theorem coverCost (a : V) (r : K) (xs : List V) (no : ¬freeEdge S a r xs) :
    S.m a r ≤ (xs.length : Int) + (doubles S a r xs).length := by
  have sub : S.edges a r ⊆ stars S a r xs := by
    intro e he
    obtain ⟨i,_,mi⟩ := List.mem_flatMap.mp he
    obtain ⟨j,_,mj⟩ := List.mem_flatMap.mp mi
    split at mj
    next h =>
      have eq := List.mem_singleton.mp mj
      subst e
      have nz : norm i j = (i,j) := by simp [norm,h.1]
      by_cases it : i ∈ xs
      · exact List.mem_flatMap.mpr ⟨i,it,List.mem_map.mpr ⟨j,(S.belongs ..).mpr h.2,nz⟩⟩
      have jt : j ∈ xs := Classical.byContradiction fun n => no ⟨i,j,it,n,h.2⟩
      exact List.mem_flatMap.mpr ⟨j,jt,List.mem_map.mpr
        ⟨i,(S.belongs ..).mpr (swapEdge h.2),(normSwap j i).trans nz⟩⟩
    next => contradiction
  have := (S.edgesUnique a r).length_le_of_subset sub
  have := starSize S a r xs
  have := S.edgeCount a r
  omega

theorem denseEscape (a b c : V) (p : List V) (lp : p.length = 4) (r : K)
    (rich : 13 ≤ S.m a r) : freeEdge S a r (p ++ [b,c]) := by
  apply Classical.byContradiction
  intro no
  have h := coverCost S a r _ no
  have u : (doubles S a r (p ++ [b,c])).length ≤ (p ++ [b,c]).length :=
    List.length_filter_le _ _
  simp only [List.length_append,lp,List.length_cons,List.length_nil] at h u
  omega

/-- If every edge meets the first block or the marked pair, at least
three of those six sites have two completions. A double center inside
the block gives a second collision, now through the apex. -/
theorem richAlternative (a b c : V) (p : List V) (lp : p.length = 4) (r : K)
    (rich : 9 ≤ S.m a r) (safe : ∀ i ∈ p, i ∉ spokes S a b c r) :
    freeEdge S a r (p ++ [b,c]) ∨
    (3 ≤ (doubles S a r (p ++ [b,c])).length ∧
     ∃ i ∈ p, ∃ j k, j ≠ k ∧ S.tri a i j r ∧ S.tri a i k r ∧
       j ∉ [b,c] ∧ k ∉ [b,c]) := by
  by_cases e : freeEdge S a r (p ++ [b,c])
  · exact Or.inl e
  have h := coverCost S a r _ e
  rw [List.length_append,lp] at h
  have l : [b,c].length = 2 := rfl
  have t : 3 ≤ (doubles S a r (p ++ [b,c])).length := by omega
  refine Or.inr ⟨t,?_⟩
  have u : (doubles S a r [b,c]).length ≤ [b,c].length := List.length_filter_le _ _
  have splitLen : (doubles S a r (p ++ [b,c])).length =
      (doubles S a r p).length + (doubles S a r [b,c]).length := by
    simp only [doubles,List.filter_append,List.length_append]
  obtain ⟨i,m⟩ := List.exists_mem_of_length_pos
    (show 0 < (doubles S a r p).length by omega)
  obtain ⟨mi,di⟩ := List.mem_filter.mp m
  obtain ⟨j,k,ne,x,y⟩ := (S.two a i r).mp (_root_.of_decide_eq_true di)
  have out (d : V) (v : S.tri a i d r) : d ∉ [b,c] := by
    intro md
    apply safe i mi
    simp only [spokes,List.mem_append,S.belongs]
    simp at md
    rcases md with rfl|rfl
    · exact Or.inl (swapEdge v)
    exact Or.inr (swapEdge v)
  exact ⟨i,mi,j,k,ne,x,y,out j x,out k y⟩
end

/- Reserve an edge of each family away from the marked sites. -/
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem reserve (a b c : V) (r : K) (rich : 9 ≤ S.m a r) :
    freeEdge S a r [b,c] := by
  apply Classical.byContradiction
  intro no
  have := coverCost S a r _ no
  have u : (doubles S a r [b,c]).length ≤ [b,c].length := List.length_filter_le _ _
  have l : [b,c].length = 2 := rfl
  omega

set_option maxHeartbeats 1300000 in
/-- A second packing. Three blocks simultaneously preserve the apex and
an external edge of each family. Two of them also avoid all marked
completions for r, and the first does so for s as well. The last two
blocks complete a packing of five disjoint collisions away from b,c.
Every radius with at least thirteen edges escapes any one of the first
three blocks together with the marked sites. -/
theorem simultaneous (bad : S.Counter) (a b c : V) (r s t : K)
    (rich : ∀ v ∈ [r,s,t], 9 ≤ S.m a v) :
    ∃ p q w : List V, ∃ rest : List (List V),
      Block S p ∧ Block S q ∧ Block S w ∧ rest.length = 2 ∧
      (∀ z ∈ rest, z.length = 4 ∧ S.bad z) ∧
      (rest.flatten ++ (w ++ (q ++ p))).Nodup ∧
      (∀ i ∈ rest.flatten ++ (w ++ (q ++ p)), i ∉ [b,c]) ∧
      a ∉ w ++ (q ++ p) ∧
      (∀ v ∈ [r,s,t], freeEdge S a v ((w ++ (q ++ p)) ++ [b,c])) ∧
      (∀ i ∈ q ++ p, i ∉ spokes S a b c r) ∧
      (∀ i ∈ p, i ∉ spokes S a b c s) ∧
      (∀ v, 13 ≤ S.m a v → ∀ z ∈ [p,q,w], freeEdge S a v (z ++ [b,c])) := by
  obtain ⟨i,j,hi,hj,rij⟩ := reserve S a b c r (rich r (by simp))
  obtain ⟨k,l,hk,hl,skl⟩ := reserve S a b c s (rich s (by simp))
  obtain ⟨m,n,hm,hn,tmn⟩ := reserve S a b c t (rich t (by simp))
  let D := [a,b,c,i,j,k,l,m,n]
  have dl : D.length = 9 := rfl
  let R := spokes S a b c r
  let U := spokes S a b c s
  have br : R.length ≤ 4 := four S a b c r
  have bu : U.length ≤ 4 := four S a b c s
  obtain ⟨p,hp,np⟩ := pick S bad (D ++ R ++ U) (by simp only [List.length_append]; omega)
  have lp := hp.1
  obtain ⟨q,hq,nq⟩ := pick S bad (p ++ D ++ R) (by simp only [List.length_append]; omega)
  have lq := hq.1
  obtain ⟨w,hw,nw⟩ := pick S bad ((q ++ p) ++ D) (by simp only [List.length_append]; omega)
  have lw := hw.1
  simp only [List.mem_append,_root_.not_or] at np nq
  let W := w ++ (q ++ p)
  have wd : ∀ x ∈ W, x ∉ D := by
    intro x h
    rcases List.mem_append.mp h with e|e
    · exact fun f => nw x e (List.mem_append_right _ f)
    rcases List.mem_append.mp e with e|e
    · exact (nq x e).1.2
    exact (np x e).1.1
  have ndw : W.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hw.2.1,List.nodup_append.mpr ⟨hq.2.1,hp.2.1,?_⟩,?_⟩
    · intro x hx y hy e
      subst y
      exact (nq x hx).1.1 hy
    · intro x hx y hy e
      subst y
      exact nw x hx (List.mem_append_left _ hy)
  let avoid := W ++ [b,c]
  let ys := all.filter (fun x => decide (x ∉ avoid))
  have an : all.Nodup := List.nodup_finRange _
  have len : 15 + 4*2 ≤ ys.length := by
    have t' := filteredLen all (fun x => decide (x ∈ avoid))
    have z : all.filter (fun x => decide (x ∈ avoid)) ⊆ avoid :=
      fun x h => of_decide_eq_true (List.mem_filter.mp h).2
    have g := List.Nodup.length_le_of_subset (an.filter _) z
    have sz : all.length = 37 := by simp [all]
    have al : avoid.length = 14 := by simp [avoid,W,lp,lq,lw]
    rw [sz] at t'
    have both : (all.filter (fun x => decide (x ∈ avoid))).length + ys.length = 37 := by
      simpa only [ys,decide_not] using t'
    omega
  obtain ⟨rest,lr,nr,sr,hr⟩ := pack S 2 ys (fun y _ => bad y) (an.filter _) len
  have avoidRest (x : V) (h : x ∈ rest.flatten) : x ∉ avoid :=
    of_decide_eq_true (List.mem_filter.mp (sr h)).2
  have out (x : V) (h : x ∈ D) (e : x ∉ [b,c]) : x ∉ W ++ [b,c] := by
    intro f
    exact (List.mem_append.mp f).elim (fun g => wd x g h) e
  refine ⟨p,q,w,rest,hp,hq,hw,lr,hr,?_,?_,?_,?_,?_,?_,?_⟩
  · exact List.nodup_append.mpr ⟨nr,ndw,fun x hx y hy e =>
      avoidRest x hx (List.mem_append_left _ (e.symm ▸ hy))⟩
  · intro x h hx
    rcases List.mem_append.mp h with g|g
    · exact avoidRest x g (List.mem_append_right _ hx)
    apply wd x g
    simp at hx
    rcases hx with rfl|rfl <;> simp [D]
  · exact fun h => wd a h (by simp [D])
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact ⟨i,j,out i (by simp [D]) hi,out j (by simp [D]) hj,rij⟩
    · exact ⟨k,l,out k (by simp [D]) hk,out l (by simp [D]) hl,skl⟩
    exact ⟨m,n,out m (by simp [D]) hm,out n (by simp [D]) hn,tmn⟩
  · intro x h
    rcases List.mem_append.mp h with e|e
    · exact (nq x e).2
    exact (np x e).1.2
  · exact fun x h => (np x h).2
  · intro v hv z hz
    apply denseEscape S a b c z _ v hv
    simp at hz
    rcases hz with rfl|rfl|rfl <;> assumption

#print axioms protectedFive
#print axioms denseEscape
#print axioms richAlternative
#print axioms simultaneous
end
end Sites827.Rect.Internal
