import Std

/- Supporting kernel checks for TwoPairs.md.
   The transcendence-degree arguments and finite-field certificate are external. -/
namespace TwoPairs
open Lean.Grind
set_option maxHeartbeats 1500000
abbrev Pt (K : Type) := K × K

section Geometry
variable {K : Type} [Field K]

def neg (p : Pt K) : Pt K := (-p.1, -p.2)
def chart (p : Pt K) : Prop := p.1*p.2 = 1
def dist2 (a b : Pt K) := (a.1-b.1)^2+(a.2-b.2)^2
def det (a b : Pt K) := a.1*b.2-a.2*b.1
def dir (x p q : Pt K) : Pt K :=
  ((x.1-p.1)*(x.1-q.1)-(x.2-p.2)*(x.2-q.2),
   (x.1-p.1)*(x.2-q.2)+(x.2-p.2)*(x.1-q.1))

-- The shared-side test for opposite completions. No division at the sample.
theorem oppositeDirection (x p : Pt K) :
    dir x p (neg p) =
      (x.1^2-x.2^2-(p.1^2-p.2^2), 2*(x.1*x.2-p.1*p.2)) := by
  apply Prod.ext <;> simp only [dir,neg] <;> grind

theorem onChart (d p z : Pt K) (hd : chart d) (hp : chart p)
    (nonzero : 2*(dir d p (neg p)).1 ≠ 0)
    (shared : det (dir d p (neg p)) (dir z p (neg p)) = 0) : chart z := by
  unfold chart at *
  unfold det at shared
  rw [oppositeDirection, oppositeDirection] at shared
  rw [oppositeDirection] at nonzero
  simp only at shared nonzero
  grind

-- Known nonreal intersections used in the divided-difference argument.
-- j is a scalar square root of -1, independent of the two vector coordinates.
theorem crossPoint (c d z : Pt K) (j : K) (hj : j*j = -1)
    (hx : 2*z.1 = c.1+d.1-j*(c.2-d.2))
    (hy : 2*z.2 = c.2+d.2+j*(c.1-d.1)) (h2 : (2:K) ≠ 0) :
    dist2 z c = 0 ∧ dist2 z d = 0 ∧ dir z c d = (0,0) := by
  have a : z.2-c.2 = -j*(z.1-c.1) := by grind
  have b : z.2-d.2 = j*(z.1-d.1) := by grind
  unfold dist2 dir
  rw [a,b]
  refine ⟨?_,?_,Prod.ext ?_ ?_⟩ <;> (try simp only) <;> grind

-- Chord parametrization of a circle and its cleared distance numerator.
def point (c : Pt K) (s u : K) : Pt K := (c.1+s,c.2+s*u)

theorem chord (c o : Pt K) (s u : K)
    (h : s*(1+u^2)=2*((o.1-c.1)+u*(o.2-c.2))) :
    dist2 (point c s u) o = dist2 c o := by
  unfold dist2 point
  have := congrArg (fun x : K => s*x) h
  simp only at *
  grind

theorem distanceNumerator (c z : Pt K) (s u n : K) (h : s*(1+u^2)=n) :
    (1+u^2)*dist2 (point c s u) z =
    (1+u^2)*dist2 c z + n*(n+2*(c.1-z.1)+2*u*(c.2-z.2)) := by
  unfold dist2 point
  rw [← h]
  simp only
  grind

-- In a common residue field, each vertex has at most one possible neighbor.
theorem noTriangle (x y z : Pt K) (diff : y ≠ z)
    (a : x.1+y.1=0 ∧ x.2+y.2=0) (b : x.1+z.1=0 ∧ x.2+z.2=0) : False := by
  apply diff
  apply Prod.ext <;> grind

-- The signed product on four labels with squared product one must be -1
-- in general position. Both choices of sign are therefore impossible.
theorem productSign (x : K) (one : x^2 = 1) (nc : x ≠ 1) : x = -1 := by
  have : (x-1)*(x+1) = 0 := by grind
  grind

theorem noBothSigns (x : K) (one : x^2 = 1) (nc : x ≠ 1) (nc' : -x ≠ 1) : False := by
  have := productSign x one nc
  grind

-- A repeat involving the fifth signed parameter e only on one side.
theorem fifthQuartic (i k e r : K)
    (score : (1+i*k)*(1+k*e^2)*(1+e^2*i) = r*(i*k*e^2)) :
    (1+i*k) + ((1+i*k)*(i+k)-i*k*r)*e^2 + (1+i*k)*i*k*e^4 = 0 := by
  grind

-- Two occupied cells in the same column give two reflected circles.
-- Translate their common vertex to the origin and use vectors v,w
-- from the original circumcenter to the two other triangle vertices.
def dot (a b : Pt K) := a.1*b.1 + a.2*b.2
def sub (a b : Pt K) : Pt K := (a.1-b.1,a.2-b.2)
def add (a b : Pt K) : Pt K := (a.1+b.1,a.2+b.2)

theorem perpendicular (a b c : Pt K) (n : dot c c ≠ 0)
    (p : dot a c = 0) (q : dot b c = 0) : det a b = 0 := by
  have e : det a b * dot c c = dot a c * det c b + dot b c * det a c := by
    unfold dot det
    grind
  rw [p,q] at e
  grind

theorem reflectedIntersection (x v w : Pt K)
    (r : dot v v = dot w w) (a : dist2 x v = dot v v) (b : dist2 x w = dot w w)
    (h : dot (sub v w) (sub v w) ≠ 0) (hx : dot x x ≠ 0) (h2 : (2:K) ≠ 0) :
    x = add v w := by
  have p : dot x (sub v w) = 0 := by
    simp only [dot,sub,dist2] at *
    grind
  have q : dot (add v w) (sub v w) = 0 := by
    simp only [dot,sub,add] at *
    grind
  have d := perpendicular x (add v w) (sub v w) h p q
  have e : dot x x = dot x (add v w) := by
    simp only [dot,add,dist2] at *
    grind
  have k (y : Pt K) (f : det x y = 0) (g : dot x x = dot x y) : x = y := by
    have e1 : dot x x * (x.1-y.1) = x.1*(dot x x-dot x y)+x.2*det x y := by
      unfold dot det
      grind
    have e2 : dot x x * (x.2-y.2) = x.2*(dot x x-dot x y)-x.1*det x y := by
      unfold dot det
      grind
    apply Prod.ext <;> grind
  exact k _ d e

-- The altitude through u for a triangle with parameters u,v,w.
theorem altitude (x s u a v b w c : K)
    (px : x*s=1) (pu : u*a=1) (pv : v*b=1) (pw : w*c=1)
    (prod : x*u*v*w = -1) :
    dot (sub (x,s) (u,a)) (sub (v,b) (w,c)) = 0 := by
  have m : (s-a)*(x*u) = u-x := by grind
  have n : (b-c)*(v*w) = w-v := by grind
  have e : (s-a)*(b-c)*(x*u*v*w) = (u-x)*(w-v) := by
    calc
      _ = ((s-a)*(x*u))*((b-c)*(v*w)) := by grind
      _ = _ := by rw [m,n]
  rw [prod] at e
  simp only [dot,sub]
  grind
end Geometry

-- The two exclusion tests and the circle capacity force a missing mate.
structure Counts where
  mates : Nat
  circles : Nat
  discrete : Nat
  total : 5 ≤ mates + circles + discrete
  mateBound : mates ≤ 2
  circleBound : circles ≤ 4
  matching : discrete ≤ 2
  separation : discrete = 0 ∨ circles = 0

theorem mustComplete (x : Counts) : 1 ≤ x.mates ∧ x.discrete = 0 := by
  have := x.total
  have := x.mateBound
  have := x.circleBound
  have := x.matching
  have := x.separation
  omega

theorem fiveSplit (x : Counts) (fourPairsExcluded : x.mates ≠ 2) :
    x.mates = 1 ∧ x.circles = 4 ∧ x.discrete = 0 := by
  obtain ⟨hm,hd⟩ := mustComplete x
  have := x.total
  have := x.mateBound
  have := x.circleBound
  omega

-- For a fixed extra site z, the six re-selections have one common
-- radius r and one alternative t i for each unsigned label i.
theorem equalPair {R : Type} (f : Fin 3 → Bool → R) (r : R) (t : Fin 3 → R)
    (allowed : ∀ i s, f i s = r ∨ f i s = t i)
    (capacity : ∀ a b c, f 0 a = r → f 1 b = r → f 2 c = r → False) :
    ∃ i, f i false = f i true := by
  have one (i : Fin 3) (h : f i false ≠ f i true) : ∃ s, f i s = r := by
    rcases allowed i false with e|e
    · exact ⟨false,e⟩
    rcases allowed i true with g|g
    · exact ⟨true,g⟩
    exact False.elim (h (e.trans g.symm))
  apply Classical.byContradiction
  intro hn
  have ne (i) : f i false ≠ f i true := fun h => hn ⟨i,h⟩
  obtain ⟨a,ha⟩ := one 0 (ne 0)
  obtain ⟨b,hb⟩ := one 1 (ne 1)
  obtain ⟨c,hc⟩ := one 2 (ne 2)
  exact capacity a b c ha hb hc

theorem sixTests {K R : Type} [Field K] (d z : Pt K) (p : Fin 3 → Pt K)
    (hd : chart d) (hp : ∀ i, chart (p i))
    (nz : ∀ i, 2*(dir d (p i) (neg (p i))).1 ≠ 0)
    (f : Fin 3 → Bool → R) (r : R) (t : Fin 3 → R)
    (allowed : ∀ i s, f i s = r ∨ f i s = t i)
    (capacity : ∀ a b c, f 0 a = r → f 1 b = r → f 2 c = r → False)
    (shared : ∀ i, f i false = f i true →
      det (dir d (p i) (neg (p i))) (dir z (p i) (neg (p i))) = 0) :
    chart z := by
  obtain ⟨i,h⟩ := equalPair f r t allowed capacity
  exact onChart d (p i) z hd (hp i) (nz i) (shared i h)

-- Four independent labels are present. m counts their opposite mates,
-- e counts sites of the possible fifth label, and off counts sites off H.
theorem fiveOnCurve (m e off : Nat)
    (large : 11 ≤ 4 + m + e + off)
    (twoPairBound : m ≤ 1) (labelBound : e ≤ 2)
    (onePairTest : 1 ≤ e → 1 ≤ m ∨ 2 ≤ e → off ≤ 1) :
    4 + m + e ≤ 5 ∧ 6 ≤ off := by
  by_cases he : 1 ≤ e
  · by_cases hp : 1 ≤ m ∨ 2 ≤ e
    · have := onePairTest he hp
      omega
    · omega
  · omega

end TwoPairs
