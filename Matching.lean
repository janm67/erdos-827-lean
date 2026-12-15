import Std

/- Kernel checks for Matching.md. The external verifier computes the
   weighted orbit graphs. This file checks their capacity bounds. -/
namespace Matching
open Lean.Grind
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

-- Algebra used for the two circles belonging to two cells.
section Geometry
variable {K : Type} [Field K]
abbrev Pt (K : Type) := K × K
def sq (p q : Pt K) := (p.1-q.1)^2+(p.2-q.2)^2
def refl (p q o : Pt K) : Pt K := (p.1+q.1-o.1,p.2+q.2-o.2)

theorem reflection (p q o : Pt K) :
    sq (refl p q o) p = sq o q ∧ sq (refl p q o) q = sq o p := by
  simp only [refl,sq]
  grind

def intersection (p q : Pt K) (t h : K) : Pt K :=
  (p.1+t*(q.1-p.1)-h*(q.2-p.2), p.2+t*(q.2-p.2)+h*(q.1-p.1))

theorem twoCircles (p q : Pt K) (t h : K) :
    sq (intersection p q t h) p = (t^2+h^2)*sq q p ∧
    sq (intersection p q t h) q = ((t-1)^2+h^2)*sq q p := by
  simp only [intersection,sq]
  grind

theorem coordinates (p q x : Pt K) (t h : K)
    (nz : sq q p ≠ 0)
    (a : t*sq q p=(x.1-p.1)*(q.1-p.1)+(x.2-p.2)*(q.2-p.2))
    (b : h*sq q p=(x.2-p.2)*(q.1-p.1)-(x.1-p.1)*(q.2-p.2)) :
    x = intersection p q t h := by
  have one : (x.1-(intersection p q t h).1)*sq q p=0 := by
    simp only [intersection]
    have := congrArg (fun z : K => z*(q.1-p.1)) a
    have := congrArg (fun z : K => z*(q.2-p.2)) b
    unfold sq at *
    grind
  have two : (x.2-(intersection p q t h).2)*sq q p=0 := by
    simp only [intersection]
    have := congrArg (fun z : K => z*(q.2-p.2)) a
    have := congrArg (fun z : K => z*(q.1-p.1)) b
    unfold sq at *
    grind
  apply Prod.ext <;> grind

theorem circleParameters (p q : Pt K) (t h r s : K)
    (a : sq (intersection p q t h) p = r) (b : sq (intersection p q t h) q = s) :
    2*t*sq q p = sq q p+r-s ∧ h^2*sq q p = r-t^2*sq q p := by
  obtain ⟨e,f⟩ := twoCircles p q t h
  rw [e] at a
  rw [f] at b
  grind

-- Three possible signed parameters in the exceptional chain fiber.
theorem chainChoices (a b c y : K)
    (repeatTest : y^2 = a^2 ∨ y^2 = b^2 ∨ y^2 = c^2 ∨ (a*b*c*y)^2 = 1)
    (na : y ≠ a) (nb : y ≠ b) (nc : y ≠ c) (both : y ≠ -b)
    (noncyclic : a*b*c*y ≠ 1) :
    y = -a ∨ y = -c ∨ a*b*c*y = -1 := by
  have factor (u v : K) (e : u^2=v^2) (ne : u≠v) : u= -v := by
    have f : (u-v)*(u+v)=0 := by grind
    grind
  rcases repeatTest with e|e|e|e
  · exact Or.inl (factor _ _ e na)
  · exact (both (factor _ _ e nb)).elim
  · exact Or.inr (Or.inl (factor _ _ e nc))
  · exact Or.inr (Or.inr (factor _ _ (by grind) noncyclic))
end Geometry

-- Each orbit has a width and a starting color. Unlisted entries have
-- width one and starting color zero. The edge list omits loops, whose
-- contribution is already included in the widths.
abbrev Pair := Nat × Nat
structure Graph where
  widths : List Pair
  edges : List Pair
  offsets : List Pair

def lookup (d i : Nat) : List Pair → Nat
  | [] => d
  | (x,v)::t => if i=x then v else lookup d i t

theorem lookupDefault (d i : Nat) (xs : List Pair)
    (h : i ∉ xs.map Prod.fst) : lookup d i xs = d := by
  induction xs with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨a,b⟩
    simp only [List.map_cons,List.mem_cons,_root_.not_or] at h
    simp [lookup,h.1,ih h.2]

def width (g : Graph) (i : Nat) := lookup 1 i g.widths
def start (g : Graph) (i : Nat) := lookup 0 i g.offsets
def color (g : Graph) (x : Pair) := start g x.1 + x.2

def check (g : Graph) (k : Nat) : Bool :=
  decide (0 < k) &&
  ((g.widths ++ g.offsets).map Prod.fst).all
    (fun i => decide (start g i + width g i ≤ k)) &&
  g.edges.all (fun e => decide (start g e.1 + width g e.1 ≤ start g e.2 ∨
                                start g e.2 + width g e.2 ≤ start g e.1))

theorem fits (g : Graph) (k : Nat) (ok : check g k = true) (i : Nat) :
    start g i + width g i ≤ k := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq,List.all_eq_true] at ok
  by_cases h : i ∈ (g.widths ++ g.offsets).map Prod.fst
  · exact ok.1.2 i h
  simp only [List.map_append,List.mem_append,_root_.not_or] at h
  unfold start width
  rw [lookupDefault _ _ _ h.2, lookupDefault _ _ _ h.1]
  have := ok.1.1
  omega

-- A slot records an orbit and a distinct slot number within that orbit.
def compatible (g : Graph) (x y : Pair) : Prop :=
  (x.1=y.1 ∧ x.2≠y.2) ∨ (x.1,y.1) ∈ g.edges ∨ (y.1,x.1) ∈ g.edges

theorem separate (g : Graph) (k : Nat) (ok : check g k = true) (x y : Pair)
    (hx : x.2 < width g x.1) (hy : y.2 < width g y.1) (h : compatible g x y) :
    color g x ≠ color g y := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  unfold color
  rcases h with ⟨e,n⟩|e|e
  · rw [e]
    omega
  · have t := ok.2 _ e
    simp only at t
    omega
  · have t := ok.2 _ e
    simp only at t
    omega

theorem bound (g : Graph) (k : Nat) (ok : check g k = true)
    (xs : List Pair) (valid : ∀ x ∈ xs, x.2 < width g x.1)
    (pairwise : xs.Pairwise (compatible g)) : xs.length ≤ k := by
  have nodup : (xs.map (color g)).Nodup := by
    unfold List.Nodup
    apply List.pairwise_map.mpr
    exact pairwise.imp_of_mem fun {x y} hx hy =>
      separate g k ok x y (valid x hx) (valid y hy)
  have incl : xs.map (color g) ⊆ List.range k := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    apply List.mem_range.mpr
    have := fits g k ok x.1
    have := valid x hx
    unfold color
    omega
  simpa using nodup.length_le_of_subset incl

def column : Graph where
  widths := [ (20006,2), (20041,2), (20055,2), (20066,2), (20074,2),
    (20121,2), (20152,2), (20175,2) ]
  edges := [ (10047,10252), (10047,10269), (10065,10103), (10116,10168), (10119,10394),
    (10138,10148), (10202,10383), (10249,10406), (10252,10269), (20017,20044),
    (20095,20101), (20107,20149), (20117,20156), (20145,20155) ]
  offsets := [ (10103,1), (10148,1), (10168,1), (10252,1), (10269,2),
    (10383,1), (10394,1), (10406,1), (20044,1), (20101,1),
    (20149,1), (20155,1), (20156,1) ]

theorem columnChecked : check column 3 = true := by decide +kernel

def chain : Graph where
  widths := [ (10003,3), (10371,2), (10444,2), (20220,2), (20469,2) ]
  edges := [ (10004,10383), (10037,10054), (10037,10408), (10037,20073), (10037,20118),
    (10037,30079), (10037,40036), (10046,10331), (10078,10449), (10090,10287),
    (10119,10231), (10151,10444), (10207,10408), (10239,10325), (10287,10301),
    (10287,20232), (10287,20296), (10287,20390), (10287,50007), (10293,10408),
    (10300,10408), (10301,10322), (10301,10480), (10301,20412), (10301,20430),
    (10301,20433), (10301,40073), (10305,10540), (10313,10371), (10371,20220),
    (10401,10594), (10408,10467), (10408,10504), (10408,10530), (10408,20026),
    (10408,20262), (10408,20438), (10428,10596), (10444,20220), (20010,20054),
    (20076,20242), (20121,20225), (20337,20457), (20342,20415), (20344,20415) ]
  offsets := [ (10037,1), (10151,2), (10207,1), (10231,1), (10287,1),
    (10293,1), (10300,1), (10313,2), (10322,1), (10325,1),
    (10331,1), (10383,1), (10449,1), (10467,1), (10480,1),
    (10504,1), (10530,1), (10540,1), (10594,1), (10596,1),
    (20026,1), (20054,1), (20220,2), (20225,1), (20242,1),
    (20262,1), (20342,1), (20344,1), (20412,1), (20430,1),
    (20433,1), (20438,1), (20457,1), (40073,1) ]

theorem chainChecked : check chain 4 = true := by decide +kernel

def disjointFirst : Graph where
  widths := [ (10001,2), (10349,2), (10411,2), (10543,2), (20129,2),
    (20213,2), (20254,2), (20355,2), (20422,2) ]
  edges := [ (10045,10118), (10051,10386), (10057,10528), (10070,10338), (10091,10365),
    (10091,10386), (10091,20015), (10091,40025), (10091,50000), (10170,10379),
    (10171,10202), (10176,10202), (10181,10386), (10202,10338), (10202,10493),
    (10202,20067), (10202,20376), (10202,20430), (10202,30096), (10234,10386),
    (10338,10393), (10338,40021), (10338,60007), (10386,10585), (10386,20188),
    (10386,20201), (10386,20271), (10386,20329), (20072,20310), (20332,20418) ]
  offsets := [ (10051,1), (10091,1), (10118,1), (10171,1), (10176,1),
    (10181,1), (10234,1), (10338,1), (10379,1), (10493,1),
    (10528,1), (10585,1), (20067,1), (20188,1), (20201,1),
    (20271,1), (20310,1), (20329,1), (20376,1), (20418,1),
    (20430,1), (30096,1) ]

theorem disjointFirstChecked : check disjointFirst 2 = true := by decide +kernel

def disjointSecond : Graph where
  widths := [ (10000,2), (10368,2), (10427,2), (10537,2), (20344,2),
    (20413,2), (40042,2) ]
  edges := [ (10063,10218), (10063,10477), (10063,10500), (10063,20212), (10063,20257),
    (10063,20407), (10063,40094), (10129,10435), (10221,10477), (10302,10596),
    (10435,10596), (10435,20169), (10435,40068), (10435,50007), (10477,50009),
    (10477,60007), (10596,10603), (10596,20075), (10596,30098), (10596,50003),
    (20015,20348), (20094,20459), (20255,20389), (20283,20373) ]
  offsets := [ (10218,1), (10302,1), (10435,1), (10477,1), (10500,1),
    (10603,1), (20075,1), (20212,1), (20257,1), (20348,1),
    (20373,1), (20389,1), (20407,1), (20459,1), (30098,1),
    (40094,1), (50003,1) ]

theorem disjointSecondChecked : check disjointSecond 2 = true := by decide +kernel

-- The site count consists of a known core (including at most one
-- separately counted mate in the column case) and the remaining slots.
def represented (g : Graph) (core n : Nat) : Prop :=
  ∃ xs : List Pair, n ≤ core + xs.length ∧
    (∀ x ∈ xs, x.2 < width g x.1) ∧ xs.Pairwise (compatible g)

theorem siteBound {g : Graph} {k core n : Nat}
    (ok : check g k = true) (h : represented g core n) : n ≤ core + k := by
  obtain ⟨xs,hn,hv,hp⟩ := h
  have := bound g k ok xs hv hp
  omega

theorem disjointBound {n : Nat}
    (h : represented disjointFirst 5 n ∨ represented disjointSecond 5 n) :
    n ≤ 7 := by
  rcases h with h | h
  · exact siteBound disjointFirstChecked h
  · exact siteBound disjointSecondChecked h

-- The geometric reduction supplies the corresponding representations.
-- Partial matchings need not be assumed.
abbrev Matrix := Fin 4 → Fin 4 → Prop

structure Reduction (n : Nat) (M : Matrix) : Prop where
  diagonal : ∀ i, ¬M i i
  reverse : ∀ a b, M a b → M b a → False
  col : ∀ a b c, M a b → M c b → a ≠ c → represented column 6 n
  path : ∀ a b c, M a b → M b c → a ≠ c → represented chain 5 n
  split : ∀ a b c d, M a b → M c d → a ≠ c → b ≠ d → a ≠ d → b ≠ c →
    represented disjointFirst 5 n ∨ represented disjointSecond 5 n

theorem oneRow {M : Matrix} {n : Nat} (h : Reduction n M) (large : 10 ≤ n)
    {a b c d : Fin 4} (ab : M a b) (cd : M c d) : a = c := by
  by_cases same : a = c
  · exact same
  exfalso
  by_cases col : b = d
  · subst d
    have := siteBound columnChecked (h.col a b c ab cd same)
    omega
  by_cases path : b = c
  · subst c
    by_cases rev : a = d
    · subst d
      exact h.reverse a b ab cd
    have := siteBound chainChecked (h.path a b d ab cd rev)
    omega
  by_cases back : a = d
  · subst d
    have := siteBound chainChecked (h.path c a b cd ab (Ne.symm path))
    omega
  have := disjointBound (h.split a b c d ab cd same col back path)
  omega

-- Two entries of a row imply the whole row by the direction lemma.
def ClosedRow (M : Matrix) : Prop :=
  ∀ a b d, M a b → M a d → b ≠ d → ∀ j, a ≠ j → M a j

theorem singletonOrRow {M : Matrix} {n : Nat} (h : Reduction n M)
    (large : 10 ≤ n) (closed : ClosedRow M) :
    (∀ a b c d, M a b → M c d → a = c ∧ b = d) ∨
    (∃ i, ∀ a b, M a b ↔ a = i ∧ a ≠ b) := by
  by_cases row : ∃ i j k, M i j ∧ M i k ∧ j ≠ k
  · obtain ⟨i,j,k,p,q,ne⟩ := row
    refine Or.inr ⟨i,?_⟩
    intro a b
    constructor
    · intro r
      exact ⟨oneRow h large r p, fun e => h.diagonal a (e.symm ▸ r)⟩
    · rintro ⟨rfl,f⟩
      exact closed _ _ _ p q ne _ f
  · left
    intro a b c d ab cd
    have := oneRow h large ab cd
    subst c
    exact ⟨rfl, Classical.byContradiction fun ne => row ⟨a,b,d,ab,cd,ne⟩⟩

-- Counts on eleven sites. At most one of the seven sites can be a mate.
-- Each unordered pair of opposite cells is a single fixed side of Q.
theorem elevenCounts (empty single stars marks sides twice : Nat)
    (sites : empty + single + stars = 7) (unique : stars ≤ 1)
    (entries : marks = single + 3*stars)
    (occupied : marks = sides + twice) (six : sides ≤ 6) :
    marks ≤ 9 ∧ 1 + 2*stars ≤ empty + twice ∧
    (twice = 0 → 1 + 2*stars ≤ empty) := by
  omega


-- A neighborhood of a vertex with two distinct completion partners
-- would supply two occupied rows for the quartet of the other sites.
-- The reason the quartet has full rank is the circle intersection argument.
def NeighborhoodTest (n : Nat) (G : Fin 5 → Fin 5 → Prop) : Prop :=
  ∀ x a b, G x a → G x b → a ≠ b →
    ∃ (M : Matrix) (i j k l : Fin 4), Reduction n M ∧ M i j ∧ M k l ∧ i ≠ k

theorem uniquePartner {n : Nat} {G : Fin 5 → Fin 5 → Prop}
    (h : NeighborhoodTest n G) (large : 10 ≤ n) {x a b : Fin 5}
    (ha : G x a) (hb : G x b) : a = b := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨_,_,_,_,_,red,p,q,f⟩ := h x a b ha hb ne
  exact f (oneRow red large p q)

-- Use the smaller endpoint first and list different edges only once.
abbrev Edge := Fin 5 × Fin 5
def endpoints (e : Edge) : List (Fin 5) := [e.1,e.2]

theorem twoPartners {n : Nat} {G : Fin 5 → Fin 5 → Prop}
    (h : NeighborhoodTest n G) (large : 10 ≤ n)
    (symm : ∀ i j, G i j → G j i) (edges : List Edge)
    (ordered : ∀ e ∈ edges, e.1 < e.2 ∧ G e.1 e.2)
    (distinct : edges.Nodup) : edges.length ≤ 2 := by
  have disjoint (e f : Edge) (he : e ∈ edges) (hf : f ∈ edges)
      (ne : e ≠ f) (z : Fin 5) (ze : z ∈ endpoints e) (zf : z ∈ endpoints f) : False := by
    obtain ⟨le,ae⟩ := ordered e he
    obtain ⟨lf,af⟩ := ordered f hf
    have be := symm _ _ ae
    have bf := symm _ _ af
    have u := @uniquePartner n G h large
    simp [endpoints] at ze zf
    rcases ze with rfl|rfl <;> rcases zf with eq|eq
    · have r := u ae (eq.symm ▸ af : G e.1 f.2)
      exact ne (Prod.ext eq r)
    · have r := u ae (eq.symm ▸ bf : G e.1 f.1)
      omega
    · have r := u be (eq.symm ▸ af : G e.2 f.2)
      omega
    · have r := u be (eq.symm ▸ bf : G e.2 f.1)
      exact ne (Prod.ext r eq)
  have both : (edges.flatMap endpoints).Nodup ∧
      (edges.flatMap endpoints).length = 2*edges.length := by
    induction edges with
    | nil => simp
    | cons e tail ih =>
      obtain ⟨hne,hd⟩ := List.nodup_cons.mp distinct
      have sub (p : Edge) (hp : p ∈ tail) : p ∈ e::tail := List.mem_cons_of_mem _ hp
      obtain ⟨nd,len⟩ := ih (fun p hp => ordered p (sub p hp)) hd
        (fun p q hp hq => disjoint p q (sub p hp) (sub q hq))
      have avoid (z : Fin 5) (hz : z ∈ endpoints e) : z ∉ tail.flatMap endpoints := by
        intro bad
        obtain ⟨f,hf,zf⟩ := List.mem_flatMap.mp bad
        exact disjoint e f (by simp) (sub f hf) (fun eq => hne (eq ▸ hf)) z hz zf
      have ax := avoid e.1 (by simp [endpoints])
      have bx := avoid e.2 (by simp [endpoints])
      have ex := (ordered e (by simp)).1
      constructor
      · change (e.1 :: e.2 :: tail.flatMap endpoints).Nodup
        simp [ax,bx,nd]
        omega
      · change (e.1 :: e.2 :: tail.flatMap endpoints).length = _
        simp only [List.length_cons]
        omega
  have incl : edges.flatMap endpoints ⊆ List.finRange 5 := by
    intro x _
    simp
  have len := both.1.length_le_of_subset incl
  rw [both.2] at len
  simp at len
  omega
end Matching
