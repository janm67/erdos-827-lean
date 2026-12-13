import Std
/-!
# A weighted design on 18 sites and a cyclic packing test

Standalone Lean 4.33.1 with Std. Run lean -j1 RoundDesign.lean.
The search is split into branches for memory use. Each branch is
checked by the kernel without native_decide or external certificates.

Part 1. An explicit solution of the aggregate equations

Use residues 0,...,16 modulo 17 and a fixed site inf = 17. Label a
finite pair by its sum mod 17, and a pair inf,i by 2i. Each label is
a perfect matching by factors and partition. Give a four-set weight 0
if two opposite edges share a label and 1 otherwise. The adjacent
transpositions swap12, swap23, swap34 show that order does not matter.
Each triple has exactly three distinct excluded fourth sites, one from
each of its edges. Theorem design verifies that the other twelve
extensions have total weight 12. This is a binary 3-(18,4,12) design.

Part 2. A necessary packing test under additional symmetry

This part investigates a stronger question. Could these weights come
from a triangle coloring with the above missing matchings, in which
translation by t of the finite sites sends color r to r+2t? Assume the
triangles of color r cover each pair not in matching r exactly once.

Here is the mathematical reduction explaining the finite test. It is
given as an argument in prose. The formal theorem noPacking starts at
the encoded packing problem, not an arbitrary geometric configuration.

Consider triangles of color 0 through inf. Their finite edges form
eight pairs partitioning 1,...,16. For a pair a<b we must have b≠17-a
since the latter is the missing partner of a. Two chosen pairs cannot
have equal undirected difference. Otherwise a nonzero translation takes
one to the other, giving one triangle two colors.

The missing partners of inf,a,b at color zero are 0,-a,-b. Hence this
triangle gives three distinct blocked assignments to four-sets
containing inf, with finite triples {a,b,0}, {a,b,-a}, {a,b,-b}.
All 24 triples must have distinct translation orbits if every weight
is at most one. Indeed translate two coincident orbits to the same
four-set. If the blocked sites differ this gives weight at least two.
If they coincide, the remaining triangle is identical, so its color
forces the same translation and the same original assignment.

The sorted cyclic gaps of a finite triple sum to 17. Their minimum
cyclic two-digit base-17 encoding determines the third gap too, hence
determines the translation orbit. Reversals are not identified.
The search takes the smallest unused endpoint first. Bits 1 through
16 record endpoints, 17 through 24 record differences, and 25 plus
each orbit code records a used triple orbit. A zero key rejects a pair
forbidden by the matching or a repeated orbit within the pair.
Packing specifies eight legal choices. complete proves that the search
finds any such packing. noPacking checks that none exists.

Only this cyclic, binary-weight case is excluded by the reduction.
Neither cyclic symmetry nor binary weights are forced in general.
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
set_option maxRecDepth 8192

theorem symmetry (i j : Site) : label i j = label j i := by
  apply Fin.ext; simp only [label]; split <;> split <;> grind

theorem factors : ∀ k : Color, ∀ i : Site, mate k i ≠ i ∧ mate k (mate k i) = i ∧
    label i (mate k i)=k := by decide +kernel

theorem partition : ∀ i j : Site, i≠j → mate (label i j) i = j := by decide +kernel

theorem partner (i j : Site) (h : i ≠ j) (k : Color) :
    label i j=k ↔ j=mate k i := by
  constructor
  · rintro rfl; exact (partition i j h).symm
  · rintro rfl; exact (factors k i).2.2

def third (a b c : Site) := mate (label a b) c

theorem threeDistinct : ∀ a b c : Site, a≠b → a≠c → b≠c →
    third a b c ≠ third a c b := by decide +kernel

theorem outside (a b c : Site) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    third a b c ∉ [a,b,c] := by
  have n := (factors (label a b) c).1
  have x := (factors (label a b) c).2.1
  have u := partition a b ab
  have v := partition b a ab.symm
  rw [symmetry b a] at v
  unfold third; simp; grind

def W (a b c d : Site) : Nat :=
  if label a b = label c d ∨ label a c = label b d ∨ label a d = label b c then 0 else 1

theorem swap12 (a b c d : Site) : W a b c d=W b a c d := by
  unfold W; rw [symmetry b a]; grind
theorem swap23 (a b c d : Site) : W a b c d=W a c b d := by
  unfold W; rw [symmetry c b]; grind
theorem swap34 (a b c d : Site) : W a b c d=W a b d c := by
  unfold W; rw [symmetry d c]; grind

def exclusions (a b c : Site) := [third a b c,third a c b,third b c a]

theorem exND (a b c : Site) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    (exclusions a b c).Nodup := by
  have x := threeDistinct a b c ab ac bc
  have y := threeDistinct b a c ab.symm bc ac
  have z := threeDistinct c a b ac.symm bc.symm ab
  unfold third at x y z
  rw [symmetry b a] at y
  rw [symmetry c a,symmetry c b] at z
  simp [exclusions,third,x,y,z]

theorem zeros {a b c d : Site} (m : d ∉ [a,b,c]) :
    W a b c d=0 ↔ d ∈ exclusions a b c := by
  simp at m
  have u := partner c d (Ne.symm m.2.2) (label a b)
  have v := partner b d (Ne.symm m.2.1) (label a c)
  have w := partner a d (Ne.symm m.1) (label b c)
  unfold W exclusions third
  simp only [List.mem_cons,List.not_mem_nil,or_false]; grind

def remaining (a b c : Site) :=
  (List.finRange 18).filter (fun d => decide (d ∉ [a,b,c]))

theorem remMem (a b c d : Site) : d ∈ remaining a b c ↔ d ∉ [a,b,c] := by
  simp [remaining]

theorem cutSize (ys : List Site) (n : ys.Nodup) :
    ((List.finRange 18).filter (fun d => decide (d ∉ ys))).length + ys.length=18 := by
  let ts := (List.finRange 18).filter (fun d => decide (d ∈ ys))
  have p : ts.Perm ys := by
    apply (List.perm_ext_iff_of_nodup (show ts.Nodup from (List.nodup_finRange _).filter _) n).mpr
    intro i; simp [ts]
  have aux (xs : List Site) : (xs.filter (fun d => decide (d ∉ ys))).length + (xs.filter (fun d => decide (d ∈ ys))).length=xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih => by_cases h : i ∈ ys <;> simp [h] at ih ⊢ <;> omega
  have z := aux (List.finRange 18)
  rw [← p.length_eq]; simpa [ts] using z

theorem design (a b c : Site) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    ((remaining a b c).map (W a b c)).sum = 12 := by
  have nd : [a,b,c].Nodup := by simp [ab,ac,bc]
  let ts := remaining a b c
  have len : ts.length+3=18 := cutSize _ nd
  let p := fun d => decide (W a b c d=0)
  have z : (ts.filter p).Perm (exclusions a b c) := by
    have n : ts.Nodup := (List.nodup_finRange _).filter _
    apply (List.perm_ext_iff_of_nodup (show (ts.filter p).Nodup from n.filter _) (exND a b c ab ac bc)).mpr
    intro d
    simp only [List.mem_filter,ts,remMem,p,decide_eq_true_eq]
    refine ⟨fun h => (zeros h.1).mp h.2,fun m => ?_⟩
    have v : d ∉ [a,b,c] := by
      have := outside a b c ab ac bc
      have := outside a c b ac ab bc.symm
      have := outside b c a bc ab.symm ac.symm
      simp [exclusions] at m
      simp at *; grind
    exact ⟨v,(zeros v).mpr m⟩
  have aux (xs : List Site) :
      (xs.map (W a b c)).sum + (xs.filter p).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      have u : W a b c i=0 ∨ W a b c i=1 := by unfold W; split <;> simp
      simp only [List.map_cons,List.sum_cons,List.filter_cons,List.length_cons]
      rcases u with h|h <;> simp [p,h] at ih ⊢ <;> omega
  have h := aux ts
  rw [z.length_eq] at h
  change _ + 3 = _ at h
  change (ts.map (W a b c)).sum = 12
  omega
#print axioms design
end Round18
namespace Round18.Cyclic
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

-- Canonical code of the translation orbit, preserving cyclic orientation.
def orbit (a b c : Nat) :=
  let lo := min (min a b) c
  let hi := max (max a b) c
  let mid := a+b+c-lo-hi
  let u := mid-lo
  let v := hi-mid
  let w := 17+lo-hi
  min (17*u+v) (min (17*v+w) (17*w+u))

def bit (i : Nat) := (1:Nat) <<< i

def key (a b : Nat) :=
  let x := orbit a b 0
  let y := orbit a b (17-a)
  let z := orbit a b (17-b)
  let t := min (b-a) (17+a-b)
  if b=17-a ∨ x=y ∨ x=z ∨ y=z then 0 else
    bit a ||| bit b ||| bit (16+t) ||| bit (25+x) ||| bit (25+y) ||| bit (25+z)

def first (mask : Nat) : Nat :=
  if (mask &&& 2) == 0 then 1 else
  if (mask &&& 4) == 0 then 2 else
  if (mask &&& 8) == 0 then 3 else
  if (mask &&& 16) == 0 then 4 else
  if (mask &&& 32) == 0 then 5 else
  if (mask &&& 64) == 0 then 6 else
  if (mask &&& 128) == 0 then 7 else
  if (mask &&& 256) == 0 then 8 else
  if (mask &&& 512) == 0 then 9 else
  if (mask &&& 1024) == 0 then 10 else
  if (mask &&& 2048) == 0 then 11 else
  if (mask &&& 4096) == 0 then 12 else
  if (mask &&& 8192) == 0 then 13 else
  if (mask &&& 16384) == 0 then 14 else
  if (mask &&& 32768) == 0 then 15 else
  if (mask &&& 65536) == 0 then 16 else
  17

def scan (u a : Nat) (next : Nat → Bool) : Nat → Bool
  | 0 => false
  | b+1 =>
    if b+1 ≤ a then false else
    let k := key a (b+1)
    (k != 0 && (k &&& u)==0 && next (u ||| k)) || scan u a next b

def search : Nat → Nat → Bool
  | 0,_ => true
  | n+1,u => scan u (first u) (search n) 16

def Admissible (u b : Nat) : Prop :=
  first u < b ∧ b ≤ 16 ∧ key (first u) b ≠ 0 ∧ (key (first u) b &&& u)=0

def Packing : Nat → Nat → Prop
  | 0,_ => True
  | n+1,u => ∃ b, Admissible u b ∧ Packing n (u ||| key (first u) b)

theorem scanComplete (u a : Nat) (next : Nat → Bool) (m b : Nat)
    (lo : a < b) (hi : b ≤ m) (nz : key a b ≠ 0) (dis : (key a b &&& u)=0)
    (v : next (u ||| key a b)=true) : scan u a next m=true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [scan,if_neg (show ¬m+1 ≤ a by omega)]
    by_cases h : b=m+1
    · subst b; simp [nz,dis,v]
    · simp [ih (by omega)]

theorem complete (n u : Nat) (h : Packing n u) : search n u=true := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,⟨lo,hi,nz,dis⟩,w⟩ := h
    exact scanComplete u (first u) (search n) 16 b lo hi nz dis (ih _ w)

set_option Elab.async false
theorem branch2 : search 7 (key 1 2)=false := by decide +kernel
theorem branch3 : search 7 (key 1 3)=false := by decide +kernel
theorem branch4 : search 7 (key 1 4)=false := by decide +kernel
theorem branch5 : search 7 (key 1 5)=false := by decide +kernel
theorem branch6 : search 7 (key 1 6)=false := by decide +kernel
theorem branch7 : search 7 (key 1 7)=false := by decide +kernel
theorem branch8 : search 7 (key 1 8)=false := by decide +kernel
theorem branch9 : search 7 (key 1 9)=false := by decide +kernel
theorem branch10 : search 7 (key 1 10)=false := by decide +kernel
theorem branch11 : search 7 (key 1 11)=false := by decide +kernel
theorem branch12 : search 7 (key 1 12)=false := by decide +kernel
theorem branch13 : search 7 (key 1 13)=false := by decide +kernel
theorem branch14 : search 7 (key 1 14)=false := by decide +kernel
theorem branch15 : search 7 (key 1 15)=false := by decide +kernel

theorem noPacking : ¬Packing 8 0 := by
  intro h
  obtain ⟨b,⟨lo,hi,nz,_⟩,w⟩ := h
  change 1 < b at lo
  change key 1 b ≠ 0 at nz
  have v : search 7 (key 1 b)=true := by
    have := complete 7 _ w
    rw [show first 0=1 by rfl,Nat.zero_or] at this
    exact this
  have e : b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 ∨ b=16 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [branch2] at v; contradiction
  · rw [branch3] at v; contradiction
  · rw [branch4] at v; contradiction
  · rw [branch5] at v; contradiction
  · rw [branch6] at v; contradiction
  · rw [branch7] at v; contradiction
  · rw [branch8] at v; contradiction
  · rw [branch9] at v; contradiction
  · rw [branch10] at v; contradiction
  · rw [branch11] at v; contradiction
  · rw [branch12] at v; contradiction
  · rw [branch13] at v; contradiction
  · rw [branch14] at v; contradiction
  · rw [branch15] at v; contradiction
  · exact nz (by decide)

#print axioms noPacking
end Round18.Cyclic
