import FanGrid

/-! Division-free tests for two overlapping constant rectangles.
The point a is the apex. All radius parameters are squared. -/
namespace Sites827.Rect.Internal
open Plane827 HullLoss827 Lean.Grind
noncomputable section
set_option maxHeartbeats 1200000
variable {K : Type} [Field K] [IsCharP K 0] (S : Config K)

def radiusEq (a i j : Pt K) (r : K) :=
  d a i * d a j * d i j = 4*r * area a i j ^ 2

theorem polyIff {a i j : V} (g : Config.good a i j) (r : K) :
    S.tri a i j r ↔ radiusEq (S.pt a) (S.pt i) (S.pt j) r := by
  let A := S.pt a
  let B := S.pt i
  let C := S.pt j
  have nz : area A B C ≠ 0 := by
    have := S.general a i j g.1 g.2.1 g.2.2
    unfold noncol at this
    unfold A B C area
    grind
  have id : d A C * d B C = area A B C ^ 2 + dotAt A B C ^ 2 := by
    unfold d area dotAt
    grind
  have cot : cotS A B C * area A B C = dotAt A B C := by unfold cotS; grind
  have metric : 4*S.rad a i j = d A B*(1+cotS A B C ^ 2) :=
    cotMetric S ((S.spec ..).mpr ⟨g,rfl⟩)
  have eq : d A B * d A C * d B C = 4*S.rad a i j * area A B C ^ 2 := by
    rw [metric]
    have w : d A C * d B C = (1+cotS A B C ^ 2)*area A B C ^ 2 := by
      rw [id,← cot]
      grind
    grind
  rw [S.spec]
  change Config.good a i j ∧ S.rad a i j = r ↔ d A B * d A C * d B C = 4*r * area A B C ^ 2
  rw [eq]
  constructor
  · rintro ⟨_,rfl⟩; rfl
  · intro h
    exact ⟨g,by grind⟩

def pairEq (a i x y : Pt K) : Prop :=
  dotAt a i x * area a i y + dotAt a i y * area a i x = 0

theorem pairOfLink {a i x y : V} (ne : x ≠ y) (h : link S x y a i) :
    pairEq (S.pt a) (S.pt i) (S.pt x) (S.pt y) := by
  obtain ⟨r,u,v⟩ := h
  have h1 := ((S.spec ..).mp u).1
  have h2 := ((S.spec ..).mp v).1
  have nz (t : V) (g : Config.good a i t) : area (S.pt a) (S.pt i) (S.pt t) ≠ 0 := by
    have := S.general a i t g.1 g.2.1 g.2.2
    unfold noncol at this
    unfold area
    grind
  have := nz x h1
  have := nz y h2
  have e := (S.pairedCot ne u v).2
  unfold Config.cot cotS at e
  unfold pairEq
  grind

def shift (a p : Pt K) : Pt K := (p.1-a.1,p.2-a.2)
def prod (x y : Pt K) : Pt K := (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1)
def det (x y : Pt K) := x.1*y.2-x.2*y.1
def residual (i x y : Pt K) : Pt K := (i.1-x.1-y.1,i.2-x.2-y.2)

omit [IsCharP K 0] in
theorem factor (a i x y : Pt K) :
    pairEq a i x y ↔
      det (prod (shift a x) (shift a y))
        (prod (shift a i) (residual (shift a i) (shift a x) (shift a y))) = 0 := by
  unfold pairEq det prod shift residual dotAt area
  grind

omit [IsCharP K 0] in
theorem along {u v w : Pt K} (nz : u.1 ^ 2 + u.2 ^ 2 ≠ 0)
    (uv : det u v = 0) (uw : det u w = 0) : det v w = 0 := by
  unfold det at *
  have h : (u.1^2 + u.2^2)*(v.1*w.2-v.2*w.1) =
      (u.1*v.1+u.2*v.2)*(u.1*w.2-u.2*w.1) -
      (u.1*w.1+u.2*w.2)*(u.1*v.2-u.2*v.1) := by grind
  rw [uv,uw] at h
  grind

theorem transfer {a i j k x y : V} (xy : x ≠ y)
    (mid : balanced (S.pt i) (S.pt j) (S.pt x) (S.pt y))
    (h : link S x y a i) (t : link S x y a k) :
    pairEq (S.pt a) (S.pt k) (S.pt i) (S.pt j) := by
  let U := prod (shift (S.pt a) (S.pt x)) (shift (S.pt a) (S.pt y))
  have g := (factor ..).mp (pairOfLink S xy h)
  have f := (factor ..).mp (pairOfLink S xy t)
  obtain ⟨r,m,n⟩ := h
  have ax := S.sep a x ((S.spec ..).mp m).1.2.1
  have ay := S.sep a y ((S.spec ..).mp n).1.2.1
  have nz : U.1^2 + U.2^2 ≠ 0 := by
    have e : U.1^2 + U.2^2 = d (S.pt a) (S.pt x)*d (S.pt a) (S.pt y) := by
      unfold U prod shift d
      grind
    rw [e]; grind
  apply (factor ..).mpr
  apply along nz
  · have eq : prod (shift (S.pt a) (S.pt i))
        (residual (shift (S.pt a) (S.pt i)) (shift (S.pt a) (S.pt x)) (shift (S.pt a) (S.pt y))) =
        (-(prod (shift (S.pt a) (S.pt i)) (shift (S.pt a) (S.pt j))).1,
         -(prod (shift (S.pt a) (S.pt i)) (shift (S.pt a) (S.pt j))).2) := by
      unfold balanced at mid
      unfold prod shift residual
      apply Prod.ext <;> grind
    rw [eq] at g
    unfold U; unfold det at g ⊢
    grind
  · have eq : residual (shift (S.pt a) (S.pt k)) (shift (S.pt a) (S.pt i)) (shift (S.pt a) (S.pt j)) =
        residual (shift (S.pt a) (S.pt k)) (shift (S.pt a) (S.pt x)) (shift (S.pt a) (S.pt y)) := by
      unfold balanced at mid
      unfold residual shift
      apply Prod.ext <;> grind
    rw [eq]; exact f

def fork (a i j k x y : V) :=
  x ≠ y ∧ i ≠ j ∧
  (∃ r, S.tri a i x r ∧ S.tri a i y r ∧ S.tri a j x r ∧ S.tri a j y r) ∧
  link S x y a k

theorem forkEq {a i j k x y : V} (h : fork S a i j k x y) :
    pairEq (S.pt a) (S.pt k) (S.pt i) (S.pt j) := by
  obtain ⟨xy,ij,⟨r,m,n,p,q⟩,t⟩ := h
  have g := ((S.spec ..).mp m).1
  have u := ((S.spec ..).mp n).1
  have v := ((S.spec ..).mp p).1
  have mid := (Plane827.square S.four (S.sep a i g.1) (S.sep a x g.2.1)
    (S.sep a j v.1) (S.sep a y u.2.1) (fun e => ij (S.inj e)) (fun e => xy (S.inj e))
    (S.general i j x ij g.2.2 v.2.2) (S.general x y i xy g.2.2.symm u.2.2.symm)
    m (swapEdge p) q (swapEdge n)).1
  exact transfer S xy mid ⟨r,m,n⟩ t

def dot (i j : Pt K) := i.1*j.1 + i.2*j.2

theorem orthogonal {a i j k : Pt K}
    (n : noncol a k i) (sep : d a j ≠ 0) (ik : i ≠ k)
    (f : pairEq a k i j) (g : pairEq a i k j) :
    dot (shift a i) (shift a j) = dot (shift a k) (shift a j) ∧
    dot (shift a i) (shift a k) = dot (shift a k) (shift a j) := by
  let U := dot (shift a i) (shift a j) - dot (shift a k) (shift a j)
  let W := dot (shift a i) (shift a k) - dot (shift a k) (shift a j)
  have e : 2*area a k i * U = 0 := by
    unfold pairEq dotAt area at f g
    unfold area U dot shift
    grind
  have z : area a k i ≠ 0 := by unfold noncol at n; unfold area; grind
  have du : U = 0 := by grind
  have dh : area a j i - area a j k ≠ 0 := by
    intro eq
    unfold U dot shift at du
    unfold area at eq
    unfold d at sep
    have h := Plane827.linear (j.1-a.1) (j.2-a.2) (-(j.2-a.2)) (j.1-a.1)
      (i.1-k.1) (i.2-k.2) (by grind) (by grind) (by grind)
    exact ik (Prod.ext (by grind) (by grind))
  have w : W*(area a j i - area a j k) = U*(area a k i + area a k j) := by
    unfold pairEq dotAt area at f
    unfold W U area dot shift
    grind
  have dw : W = 0 := by grind
  unfold U at du
  unfold W at dw
  grind

/-- Two overlapping constant rectangles, each with a further paired
row at the other rectangle's unshared row, force an orthocentric set. -/
theorem overlapping {a i j k x y u v : V}
    (h : fork S a i j k x y) (t : fork S a k j i u v) (ik : i ≠ k) :
    dot (shift (S.pt a) (S.pt i)) (shift (S.pt a) (S.pt j)) =
      dot (shift (S.pt a) (S.pt k)) (shift (S.pt a) (S.pt j)) ∧
    dot (shift (S.pt a) (S.pt i)) (shift (S.pt a) (S.pt k)) =
      dot (shift (S.pt a) (S.pt k)) (shift (S.pt a) (S.pt j)) := by
  have f := forkEq S h
  have g := forkEq S t
  obtain ⟨_,_,⟨_,m,_,p,_⟩,_⟩ := h
  obtain ⟨_,_,⟨_,n,_,_,_⟩,_⟩ := t
  exact orthogonal (S.general a k i ((S.spec ..).mp n).1.1 ((S.spec ..).mp m).1.1 ik.symm)
    (S.sep a j ((S.spec ..).mp p).1.1) (fun e => ik (S.inj e)) f g

/-- A second encoding uses a displacement from the apex to the center.
Each incidence is now quadratic in the coordinates and the displacement. -/
def bisector (a i z : Pt K) := 2 * dot (shift a i) z = d a i

omit [IsCharP K 0] in
theorem bisectorIff (a i z : Pt K) :
    bisector a i z ↔ d i (a.1+z.1,a.2+z.2) = dot z z := by
  unfold bisector d dot shift
  grind

omit [IsCharP K 0] in
theorem centerIff {a i j : V} (g : Config.good a i j) (r : K) :
    S.tri a i j r ↔ ∃ z, dot z z = r ∧
      bisector (S.pt a) (S.pt i) z ∧ bisector (S.pt a) (S.pt j) z := by
  constructor
  · intro h
    obtain ⟨_,_,_,_,_,_,o,ho⟩ := h
    refine ⟨shift (S.pt a) o,?_,(bisectorIff ..).mpr ?_,(bisectorIff ..).mpr ?_⟩ <;>
      unfold on3 d at ho <;> unfold shift dot <;> try unfold d
    all_goals grind
  · rintro ⟨z,rfl,hi,hj⟩
    exact ⟨⟨a,rfl⟩,⟨i,rfl⟩,⟨j,rfl⟩,fun e => g.1 (S.inj e),
      fun e => g.2.1 (S.inj e),fun e => g.2.2 (S.inj e),
      ((S.pt a).1+z.1,(S.pt a).2+z.2),by unfold d dot; grind,
      (bisectorIff ..).mp hi,(bisectorIff ..).mp hj⟩

def halfSum (i j k : Pt K) : Pt K :=
  ((i.1+j.1-k.1)/2,(i.2+j.2-k.2)/2)

theorem faces {a i j k : Pt K}
    (h : dot (shift a i) (shift a j) = dot (shift a k) (shift a j))
    (g : dot (shift a i) (shift a k) = dot (shift a k) (shift a j)) :
    ∃ r : K, (∃ o, on3 a i j o r) ∧ (∃ o, on3 a i k o r) ∧
      (∃ o, on3 a j k o r) ∧ (∃ o, on3 i j k o r) := by
  let c := fun x y z : Pt K => (a.1+(halfSum x y z).1,a.2+(halfSum x y z).2)
  let I := shift a i
  let J := shift a j
  let L := shift a k
  refine ⟨d a (c I J L),⟨c I J L,?_⟩,⟨c I L J,?_⟩,⟨c J L I,?_⟩,
    ⟨c I J (-L.1,-L.2),?_⟩⟩ <;>
    unfold dot shift at h g <;> unfold on3 c I J L halfSum shift d <;> grind

/-- In a stopped grid, every internal edge of one block avoids the three
marked colors. The overlap therefore produces a fourth radius. -/
theorem fourthRadius {a i j k x y u v : V}
    (h : fork S a i j k x y) (t : fork S a k j i u v) (ik : i ≠ k)
    (colors : List K) (off : ∀ r ∈ colors, ¬ S.tri a i j r) :
    ∃ r ∉ colors, S.tri a i j r ∧ S.tri a i k r ∧ S.tri a j k r ∧ S.tri i j k r := by
  obtain ⟨g,f⟩ := overlapping S h t ik
  obtain ⟨r,e1,e2,e3,e4⟩ := faces g f
  obtain ⟨_,ij,⟨_,m,_,p,_⟩,_⟩ := h
  obtain ⟨_,kj,⟨_,n,_,_,_⟩,_⟩ := t
  have ai := ((S.spec ..).mp m).1.1
  have aj := ((S.spec ..).mp p).1.1
  have ak := ((S.spec ..).mp n).1.1
  have make (b c e : V) (w : Config.good b c e)
      (z : ∃ o, on3 (S.pt b) (S.pt c) (S.pt e) o r) : S.tri b c e r :=
    ⟨⟨b,rfl⟩,⟨c,rfl⟩,⟨e,rfl⟩,fun eq => w.1 (S.inj eq),
     fun eq => w.2.1 (S.inj eq),fun eq => w.2.2 (S.inj eq),z⟩
  have first := make a i j ⟨ai,aj,ij⟩ e1
  exact ⟨r,fun z => off r z first,first,make a i k ⟨ai,ak,ik⟩ e2,
    make a j k ⟨aj,ak,kj.symm⟩ e3,make i j k ⟨ij,ik,kj.symm⟩ e4⟩

#print axioms polyIff
#print axioms centerIff
#print axioms overlapping
#print axioms fourthRadius
end
end Sites827.Rect.Internal
