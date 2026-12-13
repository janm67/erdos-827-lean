import FanNesting

/-! The two-block obstruction forces at least fifteen occupied cells.
A full row gives a pair of opposite signed cotangents inside the other
block. The statements apply in either orientation of the grid. -/
namespace Sites827.Rect.Internal
open Plane827 HullLoss827 Lean.Grind
noncomputable section
open Classical
set_option maxHeartbeats 600000
variable {K : Type} [Field K] [IsCharP K 0] (S : Config K)

def used (a : V) (r s t : K) (e : Edge) : Bool :=
  decide (e ∈ S.edges a r ∨ e ∈ S.edges a s ∨ e ∈ S.edges a t)

def fullRow (a : V) (r s t : K) (q : List V) (i : V) : Bool :=
  (q.map (norm i)).all (used S a r s t)

theorem occupancy (a b c : V) (p q : List V) (dis : ∀ i ∈ p, i ∉ q)
    (r s t : K) (rs : r ≠ s) (rt : r ≠ t) (st : s ≠ t)
    (fr : stopped S a p q [b,c] r) (fs : stopped S a p q [b,c] s)
    (ft : stopped S a p q [b,c] t) :
    S.m a r + S.m a s + S.m a t ≤
      (((grid p q).filter (used S a r s t)).length:Int) + 12 := by
  let es := S.edges a r ++ (S.edges a s ++ S.edges a t)
  have n : es.Nodup := by
    refine List.nodup_append.mpr ⟨S.edgesUnique a r, List.nodup_append.mpr
      ⟨S.edgesUnique a s,S.edgesUnique a t,fun _ m _ h => differentFans S st m h⟩,?_⟩
    intro e m f h
    rcases List.mem_append.mp h with u|u
    · exact differentFans S rs m u
    exact differentFans S rt m u
  let D := [b,c]
  have sub : es ⊆ (grid p q).filter (used S a r s t) ++
      stars S a r D ++ stars S a s D ++ stars S a t D := by
    intro e m
    have occ : used S a r s t e = true := by simpa [used,es] using m
    simp only [es,List.mem_append,List.mem_filter] at m ⊢
    rcases m with h|h|h
    · rcases gridCover S a p q D r dis fr.1 fr.2 h with z|z
      · exact Or.inl (Or.inl (Or.inl ⟨z,occ⟩))
      exact Or.inl (Or.inl (Or.inr z))
    · rcases gridCover S a p q D s dis fs.1 fs.2 h with z|z
      · exact Or.inl (Or.inl (Or.inl ⟨z,occ⟩))
      exact Or.inl (Or.inr z)
    rcases gridCover S a p q D t dis ft.1 ft.2 h with z|z
    · exact Or.inl (Or.inl (Or.inl ⟨z,occ⟩))
    exact Or.inr z
  have cap (v : K) : (stars S a v D).length ≤ 4 := by
    have u := starSize S a v D
    have w : (doubles S a v D).length ≤ D.length := List.length_filter_le _ _
    have : D.length = 2 := rfl
    omega
  have h := n.length_le_of_subset sub
  simp only [es,List.length_append] at h
  have := S.edgeCount a r
  have := S.edgeCount a s
  have := S.edgeCount a t
  have := cap r
  have := cap s
  have := cap t
  omega

theorem rowCount (f : Edge → Bool) (p q : List V) (l : q.length = 4) :
    ((grid p q).filter f).length ≤
      3*p.length + (p.filter (fun i => (q.map (norm i)).all f)).length := by
  induction p with
  | nil => simp [grid]
  | cons i p ih =>
    have eq : grid (i::p) q = q.map (norm i) ++ grid p q := by simp [grid]
    rw [eq,List.filter_append,List.length_append,List.length_cons,List.filter_cons]
    have m : (q.map (norm i)).length = 4 := by simp [l]
    have u := List.length_filter_le f (q.map (norm i))
    split
    · rw [List.length_cons]; omega
    next h =>
      have lt : ((q.map (norm i)).filter f).length < 4 := by
        apply Nat.lt_of_le_of_ne (by omega)
        intro e
        have g := List.filter_eq_self.mp
          (List.Sublist.eq_of_length List.filter_sublist (e.trans m.symm))
        exact h (List.all_eq_true.mpr g)
      omega

omit [IsCharP K 0] in
theorem edgeTri {a i j : V} {v : K} (h : norm i j ∈ S.edges a v) : S.tri a i j v := by
  unfold norm at h
  split at h
  · exact (edgeData S h).2
  exact swapEdge (edgeData S h).2

def opposed (a : V) (q : List V) (i : V) :=
  ∃ j ∈ q, ∃ k ∈ q, j ≠ k ∧ S.cot a i j ≠ 0 ∧ S.cot a i j = -S.cot a i k

theorem fullOpposed (a : V) (r s t : K) (q : List V) (l : q.length = 4)
    (n : q.Nodup) (i : V) (h : fullRow S a r s t q i = true) :
    opposed S a q i := by
  have rad (j : V) (m : j ∈ q) :
      S.tri a i j (S.rad a i j) ∧ S.rad a i j ∈ [r,s,t] := by
    have v := List.all_eq_true.mp h (norm i j) (List.mem_map.mpr ⟨j,m,rfl⟩)
    simp only [used,decide_eq_true_eq] at v
    rcases v with u|u|u <;> have x := edgeTri S u <;>
      have y := ((S.spec _ _ _ _).mp x).2 <;> rw [y] <;> simp [x]
  apply Classical.byContradiction
  intro no
  have d : (q.map (S.rad a i)).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ n
    intro j k mj mk ne eq
    have u := (rad j mj).1
    rw [eq] at u
    exact no ⟨j,mj,k,mk,ne,S.pairedCot ne u (rad k mk).1⟩
  have sub : q.map (S.rad a i) ⊆ [r,s,t] := by
    intro v hv
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp hv
    exact (rad j m).2
  have := d.length_le_of_subset sub
  simp [l] at this

/-- The selected sublist has at least three distinct sites at mass 27,
and all four sites at mass 28. Swap p and q for the column statement. -/
theorem opposedRows (a b c : V) (p q : List V) (lp : p.length = 4) (lq : q.length = 4)
    (np : p.Nodup) (nq : q.Nodup) (dis : ∀ i ∈ p, i ∉ q)
    (r s t : K) (rs : r ≠ s) (rt : r ≠ t) (st : s ≠ t)
    (fr : stopped S a p q [b,c] r) (fs : stopped S a p q [b,c] s)
    (ft : stopped S a p q [b,c] t) :
    ∃ ys : List V, ys ⊆ p ∧ ys.Nodup ∧
      S.m a r + S.m a s + S.m a t ≤ 24 + (ys.length:Int) ∧
      ∀ i ∈ ys, opposed S a q i := by
  let ys := p.filter (fullRow S a r s t q)
  have lower := occupancy S a b c p q dis r s t rs rt st fr fs ft
  have upper := rowCount (used S a r s t) p q lq
  change _ ≤ 3*p.length + ys.length at upper
  refine ⟨ys,fun _ m => (List.mem_filter.mp m).1,np.filter _,by omega,?_⟩
  exact fun i m => fullOpposed S a r s t q lq nq i (List.mem_filter.mp m).2

#print axioms occupancy
#print axioms opposedRows
end
end Sites827.Rect.Internal
