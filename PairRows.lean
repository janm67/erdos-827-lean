import Std
/-!
# Local feasibility of pair tests for one fixed factorization

Standalone Lean 4.33.1 with Std. Run lean PairRows.lean.
Independent companion to RadiusBinary.lean. The label and mate definitions
are the round-robin ones of RoundDesign.lean.

For fixed a,b give abc color f c. Row requires
* no triangle edge has its missing color, and colors are distinct as c
  varies outside a,b. Thus 16 distinct colors avoid label a b.
* If d is matched with a,b or c in color f c, the reverse arrow is
  forbidden, and no two opposite edges in abcd share a missing color.
  This last condition respects all zeros of the earlier weight design.

Theorem allPairs provides a row for each pair, using affine relabeling
of two explicit rows. This has the quantifier order ∀ pair, ∃ row.
There is no assertion that a single triangle coloring supplies all rows.
Indeed mismatch shows that the two displayed witnesses already disagree
on the triangle with vertices 0,1,inf. Other choices remain possible.

The geometric criterion needs only reverse-arrow exclusion, without
the additional restriction concerning opposite edges.
-/
namespace Round18

abbrev Site := Fin 18
abbrev Color := Fin 17
def inf : Site := 17

def label (i j : Site) : Color :=
  ⟨(if i=inf then 2*j.val else if j=inf then 2*i.val else i.val+j.val)%17, by omega⟩

def mate (k : Color) (i : Site) : Site :=
  if i=inf then ⟨(9*k.val)%17,by omega⟩ else
  if (2*i.val)%17=k.val then inf else ⟨(k.val+17-i.val)%17,by omega⟩

set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192

theorem symmetry (i j : Site) : label i j = label j i := by
  apply Fin.ext; simp only [label]; split <;> split <;> grind

theorem factors : ∀ k : Color, ∀ i : Site, mate k i ≠ i ∧ mate k (mate k i) = i ∧
    label i (mate k i)=k := by decide +kernel

theorem partition : ∀ i j : Site, i≠j → mate (label i j) i = j := by decide +kernel

abbrev Row (a b : Site) (f : Site → Color) :=
  (∀ c : Site, c≠a → c≠b →
    f c ≠ label a b ∧ f c ≠ label a c ∧ f c ≠ label b c) ∧
  (∀ c d : Site, c≠a → c≠b → d≠a → d≠b → c≠d →
    f c ≠ f d ∧
    (f c = label a d ∨ f c = label b d ∨ f c = label c d →
      f d ≠ label a c ∧ f d ≠ label b c ∧ f d ≠ label d c ∧
      label a b ≠ label c d ∧ label a c ≠ label b d ∧ label a d ≠ label b c))

def zeroOne (c : Site) : Color :=
  [0,0,11,9,0,3,16,5,12,14,13,15,4,2,7,10,8,6][c.val]?.getD 0

def zeroInf (c : Site) : Color := ⟨(5*c.val)%17, by omega⟩
theorem finiteRow : Row 0 1 zeroOne := by unfold Row; constructor <;> decide +kernel
theorem infinityRow : Row 0 inf zeroInf := by unfold Row; constructor <;> decide +kernel

abbrev Good (a b : Site) := ∃ f, Row a b f

theorem flip (a b : Site) (h : Good a b) : Good b a := by
  obtain ⟨f,u,v⟩ := h
  refine ⟨f,?_,?_⟩
  · intro c cb ca
    rw [symmetry b a]
    have := u c ca cb
    grind
  intro c d cb ca db da cd
  rw [symmetry b a]
  have := v c d ca cb da db cd
  grind

theorem pull (p : Site → Site) (q t : Color → Color)
    (inj : ∀ i j, p i = p j → i=j) (left : ∀ k, q (t k) = k)
    (lab : ∀ i j, i≠j → label (p i) (p j) = q (label i j))
    (a b : Site) (ab : a≠b) (h : Good (p a) (p b)) : Good a b := by
  obtain ⟨f,u,v⟩ := h
  refine ⟨fun i => t (f (p i)),?_,?_⟩
  · intro c ca cb
    have := u (p c) (by grind) (by grind)
    simp (disch := grind) only [lab] at this
    have := left (f (p c))
    grind
  intro c d ca cb da db cd
  have := v (p c) (p d) (by grind) (by grind) (by grind) (by grind) (by grind)
  simp (disch := grind) only [lab] at this
  have := left (f (p c))
  have := left (f (p d))
  grind

def sh (a : Color) (i : Site) : Site :=
  if i=inf then inf else ⟨(17+i.val-a.val)%17,by omega⟩
def sq (a k : Color) : Color := ⟨(34+k.val-2*a.val)%17,by omega⟩
def st (a k : Color) : Color := ⟨(k.val+2*a.val)%17,by omega⟩
theorem shiftOK : ∀ a : Color, (∀ i j, sh a i = sh a j → i=j) ∧
    (∀ k, sq a (st a k)=k) ∧ (∀ i j, i≠j → label (sh a i) (sh a j)=sq a (label i j)) :=
  by decide +kernel

def sc (a : Fin 16) (i : Site) : Site :=
  if i=inf then inf else ⟨((a.val+1)*i.val)%17,by omega⟩
def mulC (a : Fin 16) (k : Color) : Color := ⟨((a.val+1)*k.val)%17,by omega⟩
theorem scaleOK : ∀ a : Fin 16, (∀ i j, sc a i = sc a j → i=j) ∧
    (∃ t : Fin 16, ∀ k, mulC a (mulC t k)=k) ∧
    (∀ i j, i≠j → label (sc a i) (sc a j)=mulC a (label i j)) :=
  by decide +kernel

theorem origin (b : Site) (h : b≠0) : Good 0 b := by
  by_cases e : b=inf
  · subst b; exact ⟨zeroInf,infinityRow⟩
  have reach : ∀ i : Site, i≠0 → i≠inf → ∃ k : Fin 16, sc k 0=0 ∧ sc k i=1 :=
    by decide +kernel
  obtain ⟨k,z,w⟩ := reach b h e
  obtain ⟨inj,⟨t,l⟩,lab⟩ := scaleOK k
  apply pull (sc k) (mulC k) (mulC t) inj l lab _ _ (by grind)
  rw [z,w]
  exact ⟨zeroOne,finiteRow⟩

theorem firstFinite (a b : Site) (e : a≠inf) (h : a≠b) : Good a b := by
  have reach : ∀ i : Site, i≠inf → ∃ k : Color, sh k i=0 := by decide +kernel
  obtain ⟨k,z⟩ := reach a e
  obtain ⟨inj,l,lab⟩ := shiftOK k
  apply pull (sh k) (sq k) (st k) inj l lab _ _ (by grind)
  rw [z]
  exact origin _ (fun g => h (inj a b (z.trans g.symm)))

theorem allPairs (a b : Site) (h : a≠b) : ∃ f, Row a b f := by
  by_cases e : a=inf
  · exact flip b a (firstFinite b a (by grind) h.symm)
  exact firstFinite a b e h

theorem mismatch : zeroOne inf ≠ zeroInf 1 := by decide +kernel

#print axioms allPairs
end Round18
