import FanPacking

/-! Shared double centers for the rich families in Erdos 827.
Parameters are squared radii. The comparison lemma applies to arbitrary
Config points. Hyper.metric has no hypothesis about a hyperbola. -/
namespace Sites827.Rect.Internal
open Plane827 HullLoss827 Lean.Grind
noncomputable section
open Classical
set_option maxHeartbeats 600000
variable {K : Type} [Field K] [IsCharP K 0] (S : Config K)

def shared (a : V) (r s t : K) (i : V) :=
  (S.degree a r i = 2 ∧ S.degree a s i = 2) ∨
  (S.degree a r i = 2 ∧ S.degree a t i = 2) ∨
  (S.degree a s i = 2 ∧ S.degree a t i = 2)

def commonSites (a : V) (r s t : K) (xs : List V) :=
  xs.filter (fun i => decide (shared S a r s t i))

omit [IsCharP K 0] in
theorem overlapCount (a : V) (r s t : K) (xs : List V) :
    (doubles S a r xs).length + (doubles S a s xs).length +
    (doubles S a t xs).length ≤ xs.length + 2*(commonSites S a r s t xs).length := by
  unfold doubles commonSites
  induction xs with
  | nil => simp
  | cons i xs ih =>
    by_cases hr : S.degree a r i = 2 <;> by_cases hs : S.degree a s i = 2 <;>
      by_cases ht : S.degree a t i = 2 <;>
      simp [shared,hr,hs,ht] at ih ⊢ <;> omega

theorem tripleBudget (a : V) (r s t : K) (xs : List V)
    (fr : ¬freeEdge S a r xs) (fs : ¬freeEdge S a s xs) (ft : ¬freeEdge S a t xs) :
    S.m a r + S.m a s + S.m a t ≤
      4*(xs.length:Int) + 2*(commonSites S a r s t xs).length := by
  have := coverCost S a r xs fr
  have := coverCost S a s xs fs
  have := coverCost S a t xs ft
  have := overlapCount S a r s t xs
  omega

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem cotMetric {a i j : V} {r : K} (h : S.tri a i j r) :
    4*r = d (S.pt a) (S.pt i)*(1+S.cot a i j ^ 2) := by
  have g := ((S.spec _ _ _ _).mp h).1
  obtain ⟨_,_,_,_,_,_,o,u⟩ := h
  exact Hyper.metric u (S.general a i j g.1 g.2.1 g.2.2) (S.sep a i g.1)

theorem cotOrder {a i j k : V} {r s : K} (rs : r < s)
    (x : S.tri a i j r) (y : S.tri a i k s)
    (p : 0 < S.cot a i j) (q : 0 < S.cot a i k) :
    S.cot a i j < S.cot a i k := by
  have u := cotMetric S x
  have v := cotMetric S y
  have sq (z : K) : 0 ≤ z^2 := by
    by_cases h : 0 ≤ z
    · have := OrderedRing.mul_nonneg h h; grind
    have := OrderedRing.mul_pos (show 0 < -z by grind) (show 0 < -z by grind)
    grind
  have dn : 0 ≤ d (S.pt a) (S.pt i) := by
    unfold d
    have := sq ((S.pt a).1 - (S.pt i).1)
    have := sq ((S.pt a).2 - (S.pt i).2)
    grind
  apply Classical.byContradiction
  intro neg
  have h := OrderedRing.mul_nonneg (show 0 ≤ S.cot a i j - S.cot a i k by grind)
    (show 0 ≤ S.cot a i j + S.cot a i k by grind)
  have := OrderedRing.mul_nonneg dn h
  grind

/-- Two nested opposite pairs on a single chord, written in increasing
order of signed cotangent. The four completion sites are distinct. -/
def Nested (a i : V) (r s : K) :=
  ∃ x y z w : V, [x,y,z,w].Nodup ∧
    S.tri a i x s ∧ S.tri a i y r ∧ S.tri a i z r ∧ S.tri a i w s ∧
    S.cot a i x < S.cot a i y ∧ S.cot a i y < 0 ∧
    0 < S.cot a i z ∧ S.cot a i z < S.cot a i w ∧
    S.cot a i x = - S.cot a i w ∧ S.cot a i y = - S.cot a i z

theorem nesting {a i : V} {r s : K} (rs : r < s)
    (dr : S.degree a r i = 2) (ds : S.degree a s i = 2) : Nested S a i r s := by
  obtain ⟨z,y,hz,hy,pz,ny⟩ := (S.twiceSigns a i r).mp dr
  obtain ⟨w,x,hw,hx,pw,nx⟩ := (S.twiceSigns a i s).mp ds
  have zy := cotOrder S rs hz hw pz pw
  have xy := (S.pairedCot (show x ≠ w by intro h; subst w; grind) hx hw).2
  have yz := (S.pairedCot (show y ≠ z by intro h; subst z; grind) hy hz).2
  exact ⟨x,y,z,w,by simp; grind,hx,hy,hz,hw,by grind,ny,pz,zy,xy,yz⟩

def Layered (a i : V) (r s t : K) :=
  Nested S a i r s ∨ Nested S a i r t ∨ Nested S a i s t

theorem twoLayered (a : V) (xs : List V) (nd : xs.Nodup) (len : xs.length = 6)
    (r s t : K) (rs : r < s) (st : s < t)
    (mass : 27 ≤ S.m a r + S.m a s + S.m a t)
    (fr : ¬freeEdge S a r xs) (fs : ¬freeEdge S a s xs) (ft : ¬freeEdge S a t xs) :
    ∃ i ∈ xs, ∃ j ∈ xs, i ≠ j ∧ Layered S a i r s t ∧ Layered S a j r s t := by
  let ys := commonSites S a r s t xs
  have n : ys.Nodup := nd.filter _
  have l : 2 ≤ ys.length := by
    have := tripleBudget S a r s t xs fr fs ft
    unfold ys
    omega
  have hit (i : V) (m : i ∈ ys) : i ∈ xs ∧ Layered S a i r s t := by
    obtain ⟨mi,di⟩ := List.mem_filter.mp m
    refine ⟨mi,?_⟩
    rcases (_root_.of_decide_eq_true di) with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
    · exact Or.inl (nesting S rs u v)
    · exact Or.inr (Or.inl (nesting S (by grind) u v))
    exact Or.inr (Or.inr (nesting S st u v))
  obtain ⟨i,mi⟩ := List.exists_mem_of_length_pos (show 0 < ys.length by omega)
  have := List.length_erase_of_mem mi
  obtain ⟨j,mj⟩ := List.exists_mem_of_length_pos (show 0 < (ys.erase i).length by omega)
  have ⟨ne,m⟩ := n.mem_erase_iff.mp mj
  exact ⟨i,(hit i mi).1,j,(hit j m).1,ne.symm,(hit i mi).2,(hit j m).2⟩

section
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

omit [IsCharP K 0] in
theorem edgeData {a i j : V} {r : K} (m : (i,j) ∈ S.edges a r) :
    i < j ∧ S.tri a i j r := by
  obtain ⟨x,_,u⟩ := List.mem_flatMap.mp m
  obtain ⟨y,_,v⟩ := List.mem_flatMap.mp u
  split at v <;> simp_all

theorem differentFans {a : V} {r s : K} (ne : r ≠ s)
    {e f : Edge} (m : e ∈ S.edges a r) (n : f ∈ S.edges a s) : e ≠ f := by
  rintro rfl
  rcases e with ⟨i,j⟩
  have u := ((S.spec _ _ _ _).mp (edgeData S m).2).2
  have v := ((S.spec _ _ _ _).mp (edgeData S n).2).2
  exact ne (u.symm.trans v)

def grid (p q : List V) : List Edge := p.flatMap (fun i => q.map (norm i))

theorem gridSize (p q : List V) : (grid p q).length = p.length * q.length := by
  unfold grid
  induction p with
  | nil => simp
  | cons i p ih => simp [ih,Nat.add_mul,Nat.add_comm]

/-- Every edge not meeting the marked set must cross the two blocks. -/
theorem gridCover (a : V) (p q D : List V) (r : K) (dis : ∀ i ∈ p, i ∉ q)
    (f : ¬ freeEdge S a r (p ++ D)) (g : ¬ freeEdge S a r (q ++ D))
    {e : Edge} (m : e ∈ S.edges a r) :
    e ∈ grid p q ∨ e ∈ stars S a r D := by
  rcases e with ⟨i,j⟩
  obtain ⟨lt,u⟩ := edgeData S m
  have eq : norm i j = (i,j) := by simp [norm,lt]
  have rev := (normSwap j i).trans eq
  by_cases x : i ∈ D
  · exact Or.inr (List.mem_flatMap.mpr ⟨i,x,List.mem_map.mpr ⟨j,(S.belongs ..).mpr u,eq⟩⟩)
  by_cases y : j ∈ D
  · exact Or.inr (List.mem_flatMap.mpr ⟨j,y,List.mem_map.mpr ⟨i,(S.belongs ..).mpr (swapEdge u),rev⟩⟩)
  have hit (z : List V) (h : ¬ freeEdge S a r (z ++ D)) : i ∈ z ∨ j ∈ z := by
    by_cases b : i ∈ z
    · exact Or.inl b
    by_cases c : j ∈ z
    · exact Or.inr c
    exact False.elim (h ⟨i,j,by simp [x,b],by simp [y,c],u⟩)
  left
  rcases hit p f with ip|jp
  · have jq := (hit q g).resolve_left (dis i ip)
    exact List.mem_flatMap.mpr ⟨i,ip,List.mem_map.mpr ⟨j,jq,eq⟩⟩
  have iq := (hit q g).resolve_right (dis j jp)
  exact List.mem_flatMap.mpr ⟨j,jp,List.mem_map.mpr ⟨i,iq,rev⟩⟩

def stopped (a : V) (p q D : List V) (r : K) :=
  ¬freeEdge S a r (p ++ D) ∧ ¬freeEdge S a r (q ++ D)

theorem gridBudget (a : V) (p q D : List V) (dis : ∀ i ∈ p, i ∉ q)
    (r s t : K) (rs : r ≠ s) (rt : r ≠ t) (st : s ≠ t)
    (fr : stopped S a p q D r) (fs : stopped S a p q D s) (ft : stopped S a p q D t) :
    S.m a r + S.m a s + S.m a t ≤
      ((p.length*q.length:Nat):Int) + (stars S a r D).length +
        (stars S a s D).length + (stars S a t D).length := by
  let es := S.edges a r ++ (S.edges a s ++ S.edges a t)
  have n : es.Nodup := by
    refine List.nodup_append.mpr ⟨S.edgesUnique a r, List.nodup_append.mpr
      ⟨S.edgesUnique a s,S.edgesUnique a t,fun _ m _ h => differentFans S st m h⟩,?_⟩
    intro e m f h
    rcases List.mem_append.mp h with u|u
    · exact differentFans S rs m u
    exact differentFans S rt m u
  have sub : es ⊆ grid p q ++ stars S a r D ++ stars S a s D ++ stars S a t D := by
    intro e m
    simp only [es,List.mem_append] at m ⊢
    rcases m with h|h|h
    · exact Or.inl (Or.inl (gridCover S a p q D r dis fr.1 fr.2 h))
    · rcases gridCover S a p q D s dis fs.1 fs.2 h with z|z
      · exact Or.inl (Or.inl (Or.inl z))
      exact Or.inl (Or.inr z)
    rcases gridCover S a p q D t dis ft.1 ft.2 h with z|z
    · exact Or.inl (Or.inl (Or.inl z))
    exact Or.inr z
  have h := n.length_le_of_subset sub
  simp only [es,List.length_append,gridSize] at h
  have := S.edgeCount a r
  have := S.edgeCount a s
  have := S.edgeCount a t
  omega

omit [IsCharP K 0] in
theorem markedCost (a b c : V) (r : K) :
    ((stars S a r [b,c]).length:Int) = S.degree a r b + S.degree a r c := by
  simp only [stars,List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_map,
    List.length_nil,Nat.add_zero,Int.natCast_add,S.cardinal]

theorem twoBlockLimit (a b c : V) (p q : List V) (lp : p.length = 4) (lq : q.length = 4)
    (dis : ∀ i ∈ p, i ∉ q) (r s t : K) (rs : r ≠ s) (rt : r ≠ t) (st : s ≠ t)
    (fr : stopped S a p q [b,c] r) (fs : stopped S a p q [b,c] s)
    (ft : stopped S a p q [b,c] t) :
    S.m a r + S.m a s + S.m a t ≤ 28 ∧
    S.m a r + S.m a s + S.m a t ≤ 16 +
      (S.degree a r b + S.degree a s b + S.degree a t b) +
      (S.degree a r c + S.degree a s c + S.degree a t c) := by
  have h := gridBudget S a p q [b,c] dis r s t rs rt st fr fs ft
  rw [markedCost,markedCost,markedCost,lp,lq] at h
  have lim (x : V) (v : K) : S.degree a v x ≤ 2 := by have := S.cap a x v; omega
  have := lim b r
  have := lim b s
  have := lim b t
  have := lim c r
  have := lim c s
  have := lim c t
  omega
end

/-- The positive leaves at the three radii are strictly ordered.
The negatives are in reverse order. -/
def TripleNest (a i : V) (r s t : K) :=
  ∃ x y z u v w : V, [x,y,z,u,v,w].Nodup ∧
    S.tri a i x t ∧ S.tri a i y s ∧ S.tri a i z r ∧
    S.tri a i u r ∧ S.tri a i v s ∧ S.tri a i w t ∧
    S.cot a i x < S.cot a i y ∧ S.cot a i y < S.cot a i z ∧
    S.cot a i z < 0 ∧ 0 < S.cot a i u ∧
    S.cot a i u < S.cot a i v ∧ S.cot a i v < S.cot a i w ∧
    S.cot a i x = - S.cot a i w ∧ S.cot a i y = - S.cot a i v ∧
    S.cot a i z = - S.cot a i u

theorem tripleNestOfSix {a i : V} {r s t : K} (rs : r < s) (st : s < t)
    (six : 6 ≤ S.degree a r i + S.degree a s i + S.degree a t i) :
    TripleNest S a i r s t := by
  have cr := S.cap a i r
  have cs := S.cap a i s
  have ct := S.cap a i t
  obtain ⟨u,z,hu,hz,pu,nz⟩ := (S.twiceSigns a i r).mp (by omega)
  obtain ⟨v,y,hv,hy,pv,ny⟩ := (S.twiceSigns a i s).mp (by omega)
  obtain ⟨w,x,hw,hx,pw,nx⟩ := (S.twiceSigns a i t).mp (by omega)
  clear cr cs ct six
  have uv := cotOrder S rs hu hv pu pv
  have vw := cotOrder S st hv hw pv pw
  have xw := (S.pairedCot (show x ≠ w by intro h; subst w; grind) hx hw).2
  have yv := (S.pairedCot (show y ≠ v by intro h; subst v; grind) hy hv).2
  have zu := (S.pairedCot (show z ≠ u by intro h; subst u; grind) hz hu).2
  exact ⟨x,y,z,u,v,w,by simp; repeat' apply And.intro <;> grind,hx,hy,hz,hu,hv,hw,by grind,by grind,nz,pu,uv,vw,xw,yv,zu⟩

theorem twoBlockRigidity (a b c : V) (p q : List V) (lp : p.length = 4) (lq : q.length = 4)
    (dis : ∀ i ∈ p, i ∉ q) (r s t : K) (rs : r < s) (st : s < t)
    (rich : 9 ≤ S.m a r ∧ 9 ≤ S.m a s ∧ 9 ≤ S.m a t)
    (fr : stopped S a p q [b,c] r) (fs : stopped S a p q [b,c] s)
    (ft : stopped S a p q [b,c] t) :
    S.m a r + S.m a s + S.m a t ≤ 28 ∧
    (TripleNest S a b r s t ∨ TripleNest S a c r s t) ∧
    (S.m a r + S.m a s + S.m a t = 28 →
      TripleNest S a b r s t ∧ TripleNest S a c r s t) := by
  obtain ⟨lim,cost⟩ := twoBlockLimit S a b c p q lp lq dis r s t
    (by grind) (by grind) (by grind) fr fs ft
  have cap (i : V) : S.degree a r i + S.degree a s i + S.degree a t i ≤ 6 := by
    have := S.cap a i r
    have := S.cap a i s
    have := S.cap a i t
    omega
  have := cap b
  have := cap c
  refine ⟨lim,?_,?_⟩
  · by_cases h : 6 ≤ S.degree a r b + S.degree a s b + S.degree a t b
    · exact Or.inl (tripleNestOfSix S rs st h)
    exact Or.inr (tripleNestOfSix S rs st (by omega))
  · intro h
    exact ⟨tripleNestOfSix S rs st (by omega),tripleNestOfSix S rs st (by omega)⟩

#print axioms twoLayered
#print axioms gridBudget
#print axioms twoBlockLimit
#print axioms twoBlockRigidity
end
end Sites827.Rect.Internal
