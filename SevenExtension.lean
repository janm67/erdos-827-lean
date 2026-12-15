import Std

/- Supporting kernel checks for SevenExtension.md. The passage to finite
   characteristic and generation of the orbit graphs are external. -/
namespace SevenExtension
open Lean.Grind
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

section Geometry
variable {K : Type} [Field K]
abbrev Pt (K : Type) := K × K
def add (a b : Pt K) : Pt K := (a.1+b.1, a.2+b.2)
def refl (s a : Pt K) : Pt K := (s.1-a.1, s.2-a.2)
def norm (a : Pt K) := a.1^2+a.2^2
def sq (a b : Pt K) := norm (refl a b)
def on3 (a b c o : Pt K) (r : K) := sq a o=r ∧ sq b o=r ∧ sq c o=r

-- The two types of transversal triples of the three complementary pairs.
theorem star (a b c d : Pt K) (r : K)
    (hb : norm b=r) (hc : norm c=r) (hd : norm d=r) :
    on3 (add a b) (add a c) (add a d) a r := by
  unfold on3 sq refl add
  unfold norm at *
  grind

theorem triangle (a b c : Pt K) (r : K)
    (ha : norm a=r) (hb : norm b=r) (hc : norm c=r) :
    on3 (add a b) (add a c) (add b c) (add (add a b) c) r := by
  unfold on3 sq refl add norm
  unfold norm at *
  grind

theorem complementary (a b c d : Pt K) :
    refl (add (add a b) (add c d)) (add a c) = add b d := by
  apply Prod.ext <;> simp only [refl,add] <;> grind

-- Two complete complementary pairs give a repeat by central symmetry.
theorem opposite (s a b o : Pt K) (r : K)
    (h : on3 a (refl s a) b o r) :
    on3 a (refl s a) (refl s b) (refl s o) r := by
  unfold on3 sq norm refl at *
  grind

-- Recover one of the four original points from its three incident sums.
theorem recover (a b c : Pt K) :
    refl (add (add a b) (add a c)) (add b c) = add a a := by
  apply Prod.ext <;> simp only [refl,add] <;> grind

-- The exceptional point at the intersection of two circles through zero.
theorem intersection (o q : Pt K) (r : K) (ho : norm o=r) (hq : norm q=r) :
    sq (add o q) o=r ∧ sq (add o q) q=r := by
  unfold sq norm refl add
  unfold norm at *
  grind

-- Two divided-difference rows with invertible determinant prevent a collision.
theorem separate (x y u v a b c d : K)
    (first : a*(x-u)+b*(y-v)=0) (second : c*(x-u)+d*(y-v)=0)
    (nz : a*d-b*c ≠ 0) : x=u ∧ y=v := by
  have p : (a*d-b*c)*(x-u)=0 := by grind
  have q : (a*d-b*c)*(y-v)=0 := by grind
  grind
end Geometry

abbrev Point := Int × Int
def sub (a b : Point) : Point := (a.1-b.1,a.2-b.2)
def det (a b : Point) := a.1*b.2-a.2*b.1
def area (a b c : Point) := det (sub b a) (sub c a)
def dist2 (a b : Point) :=
  let v := sub a b
  v.1*v.1+v.2*v.2
def incircle (a b c d : Point) :=
  dist2 a b * area a c d - dist2 a c * area a b d + dist2 a d * area a b c

def choose {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, x::xs => (choose k xs).map (x :: ·) ++ choose (k+1) xs

def original : List Point := [(5,0),(4,3),(3,4),(-4,3)]
def core := (choose 2 original).map (fun
  | [a,b] => (a.1+b.1,a.2+b.2)
  | _ => (0,0))
def sites := core ++ [(1,1)]
def general : Bool :=
  sites.length == 7 && decide sites.Nodup &&
  (choose 3 sites).all (fun
    | [a,b,c] => area a b c != 0
    | _ => false) &&
  (choose 4 sites).all (fun
    | [a,b,c,d] => incircle a b c d != 0
    | _ => false)

def ratio : List Point → Int × Int
  | [a,b,c] => (dist2 a b * dist2 b c * dist2 c a, area a b c * area a b c)
  | _ => (0,0)
def repeatIn (s : List Point) : Bool :=
  (choose 2 ((choose 3 s).map ratio)).any (fun
    | [r,t] => r.1*t.2 == r.2*t.1
    | _ => false)

theorem exampleGeneral : general = true ∧
    original.all (fun a => dist2 a (0,0) == 25) = true := by decide +kernel
theorem exampleCoverage :
    (choose 4 core).all repeatIn = true ∧
    (choose 5 sites).all repeatIn = true := by decide +kernel

-- Entries are (degree, zero-based position among factors of that degree).
-- The two roots of the sole loop, in the second graph, are split below.
abbrev Node := Nat × Nat
abbrev Graph := List (Node × Node)
def edges4 : Graph :=
  [((1,11),(1,103)), ((1,43),(1,84)), ((1,43),(1,103)), ((1,43),(1,112)),
   ((1,43),(2,15)), ((1,43),(2,70)), ((1,43),(2,88)), ((1,43),(4,7)),
   ((1,73),(1,103)), ((1,103),(4,1)), ((1,103),(6,1)),
   ((2,7),(2,35)), ((2,34),(2,84))]
-- Tag the two distinct roots of (2,4) by (2,4) and (2,5).
-- There are no other incident edges at either tag.
def edges5 : Graph :=
  [((1,3),(1,24)), ((1,4),(1,19)), ((1,6),(1,22)), ((1,8),(1,11)),
   ((2,4),(2,5))]

def red4 : List Node := [(1,11),(1,43),(1,73),(4,1),(6,1),(2,7),(2,34)]
def red5 : List Node := [(1,3),(1,4),(1,6),(1,8),(2,4)]
def split (g : Graph) (red : List Node) :=
  g.all fun e => red.contains e.1 != red.contains e.2

theorem bipartite : split edges4 red4 = true ∧ split edges5 red5 = true := by
  decide +kernel

def adjacent (g : Graph) (x y : Node) := (x,y) ∈ g ∨ (y,x) ∈ g
theorem noThree (g : Graph) (red : List Node) (ok : split g red = true)
    (x y z : Node) (a : adjacent g x y) (b : adjacent g x z)
    (c : adjacent g y z) : False := by
  have ne : ∀ u v, adjacent g u v → red.contains u ≠ red.contains v := by
    intro u v e
    unfold split at ok
    rcases e with e|e
    · simpa using List.all_eq_true.mp ok (u,v) e
    · exact Ne.symm (by simpa using List.all_eq_true.mp ok (v,u) e)
  have f := ne _ _ a
  have h := ne _ _ b
  have i := ne _ _ c
  grind

theorem fourParameters (d : Nat) (old : d ≤ 5) (excluded : d = 5 → False) :
    d ≤ 4 := by
  have ne : d ≠ 5 := excluded
  omega

#print axioms triangle
#print axioms separate
#print axioms exampleGeneral
#print axioms exampleCoverage
#print axioms bipartite
#print axioms noThree
end SevenExtension
