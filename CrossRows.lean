import Std
/-!
# Erdős 827 • how far the six-row example is from passing

Standalone Lean 4.33.1 with Std. Run lean CrossRows.lean.
The new material starts after SixRows.midpointData near the end.
The earlier header describes the example included in this file.

The round-robin model prescribes weight zero exactly when two opposite
edges have the same label. Every other four-set has weight one. The
general geometric result in RadiusCross.lean requires no such assumption.

In Tests the rows a,b,c,d,e,f are for 01,03,05,13,15,35 respectively.
Passed asks for at most one visible match for each pair of distinct
outsiders. Each of four faces tests 91 unordered pairs in both orders.
Tests retains only a subset of the other necessary conditions, so a lower
bound proved from it also applies with all the other constraints imposed.

Theorem noRepair fixes just 03 and 13. Coverage forces the color at 01x
to be one of 3, 4, label(x,3) for x in {12,14,16}. Tests using the outside
pairs {12,4} and {14,15} exclude the third option for 12 and 14.
A prescribed zero excludes it for 16. This violates row injectivity.

Two further obstructions, no05 and no15, deal with the remaining choices
of two opposite rows to change. Unchanged faces are impossible by direct
collision checks. Theorem atLeastThree combines these results.
Equality here compares row functions. Set the unused entries on each
row's own two endpoints to zero, as in the original tables, to compare
only meaningful inputs. None of the test hypotheses use those entries.

The lower bound concerns repairs of the displayed assignment. Neither
existence nor nonexistence of a completely new assignment follows.
-/
/-!
# Erdős 827 • a midpoint obstruction and a six-row test

Standalone Lean 4.33.1 with Std. Run lean FourRows.lean.
The first part includes the earlier PairConflict examples.
Progression and SixRows contain the new results.

Scope. In the round-robin model, the finite labels are residues mod 17.
Label ij by i+j and i,inf by 2i. We assume the indicated zeros of the
design, meaning a four-set with equally labeled opposite edges cannot
receive a charge. This extra condition is built into Row. No translation
symmetry of the triangle colors is assumed. The balance law is supplied
as a hypothesis here and proved for actual configurations in RadiusGlue.

For finite distinct a,b write m=(a+b)/2. Row mb cannot send x to a
via the moving site. Indeed that would force color x+a. With finite x
the partner d of m has b+d=m+x, so the charge to d hits a prescribed
zero. For x=inf the charge to a itself hits a prescribed zero.
The other endpoint is symmetric. Thus all three contributions at amb
must come from row ab targeting m. See Progression.forced.

In particular the previous examples at 019,015,013 fail upon adding
the midpoint of 19,05,03, respectively. These are individual witnesses,
not exclusions of the numerical patterns.

SixRows checks a common assignment on 01,03,05,13,15,35. It verifies
all six Row and Cap predicates, six midpoint counts, twelve Joint
conditions, the four face counts, one internal charge and exactly one
collision for each full five-set using the four sites and one outsider.
The checks involving two outsiders then exhibit failures. In particular
on 0,1,3,14,15 three distinct equalities are already visible. Thus
these tables demonstrate the limits of the selected constraints.
The search for the numbers is external. All stated finite checks are
verified by Lean's kernel on the explicit tables.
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

def countIn (a b c : Site) (f : Site → Color) : Nat :=
  ((List.finRange 18).filter fun x =>
    x != a && x != b && x != c && mate (f x) x == c).length

abbrev Cap (a b : Site) (f : Site → Color) :=
  ∀ c : Site, c≠a → c≠b → countIn a b c f ≤ 3

def points (a b x y : Site) (f : Site → Color) : Bool :=
  f x == label a y || f x == label b y || f x == label x y

abbrev Joint (a b c : Site) (f g : Site → Color) :=
  f c = g b ∧
  (∀ x : Site, x≠a → x≠b → x≠c → f x ≠ g x ∧
    (points a b x c f && points a c x b g) = false) ∧
  (∀ x y : Site, x≠a → x≠b → x≠c → y≠a → y≠b → y≠c →
     f x = g y → g x ≠ f y)

def zeroThree (c : Site) : Color :=
  [0,9,6,0,15,0,11,8,16,5,12,1,2,14,4,13,10,7][c.val]?.getD 0

theorem local03 : Row 0 3 zeroThree := by unfold Row; constructor <;> decide +kernel
theorem cap01 : Cap 0 1 zeroOne := by decide +kernel
theorem cap03 : Cap 0 3 zeroThree := by decide +kernel
theorem joint013 : Joint 0 1 3 zeroOne zeroThree := by decide +kernel
theorem tooMany : countIn 0 1 3 zeroOne = 2 ∧ countIn 0 3 1 zeroThree = 2 :=
  by decide +kernel

theorem noThird (h : Site → Color) :
    countIn 0 1 3 zeroOne + countIn 0 3 1 zeroThree + countIn 1 3 0 h ≠ 3 := by
  obtain ⟨i,j⟩ := tooMany
  omega

def zeroNine (c : Site) : Color :=
  [0,14,4,16,3,8,13,1,11,0,6,10,5,7,0,2,15,12][c.val]?.getD 0
def oneNine (c : Site) : Color :=
  [14,0,8,6,9,7,1,2,15,0,4,16,3,12,11,0,13,5][c.val]?.getD 0

theorem local09 : Row 0 9 zeroNine := by unfold Row; constructor <;> decide +kernel
theorem local19 : Row 1 9 oneNine := by unfold Row; constructor <;> decide +kernel
theorem cap09 : Cap 0 9 zeroNine := by decide +kernel
theorem cap19 : Cap 1 9 oneNine := by decide +kernel

theorem joint019 : Joint 0 1 9 zeroOne zeroNine := by decide +kernel
theorem joint109 : Joint 1 0 9 zeroOne oneNine := by decide +kernel
theorem joint901 : Joint 9 0 1 zeroNine oneNine := by decide +kernel

theorem exact019 : countIn 0 1 9 zeroOne = 3 ∧ countIn 0 9 1 zeroNine = 0 ∧
    countIn 1 9 0 oneNine = 0 := by decide +kernel

def cross (x y : Site) : Nat :=
  [zeroOne x == zeroNine y, zeroOne x == oneNine y,
   zeroNine x == zeroOne y, zeroNine x == oneNine y,
   oneNine x == zeroOne y, oneNine x == zeroNine y].count true

theorem atMostOne : ∀ x y : Site, x≠0 → x≠1 → x≠9 → y≠0 → y≠1 → y≠9 →
    x≠y → cross x y ≤ 1 := by decide +kernel

namespace Model5
def zeroFive (c : Site) : Color :=
  [0, 3, 0, 10, 2, 0, 8, 4, 7, 15, 6, 12, 1, 16, 11, 13, 14, 9][c.val]?.getD 0
def oneFive (c : Site) : Color :=
  [3, 0, 12, 15, 10, 0, 13, 2, 8, 16, 0, 4, 14, 9, 1, 11, 5, 7][c.val]?.getD 0

theorem local05 : Row 0 5 zeroFive := by unfold Row; constructor <;> decide +kernel
theorem local15 : Row 1 5 oneFive := by unfold Row; constructor <;> decide +kernel
theorem cap05 : Cap 0 5 zeroFive := by decide +kernel
theorem cap15 : Cap 1 5 oneFive := by decide +kernel

theorem joint015 : Joint 0 1 5 zeroOne zeroFive := by decide +kernel
theorem joint105 : Joint 1 0 5 zeroOne oneFive := by decide +kernel
theorem joint501 : Joint 5 0 1 zeroFive oneFive := by decide +kernel

theorem exact015 : countIn 0 1 5 zeroOne = 1 ∧ countIn 0 5 1 zeroFive = 1 ∧
    countIn 1 5 0 oneFive = 1 := by decide +kernel

def cross (x y : Site) : Nat :=
  [zeroOne x == zeroFive y, zeroOne x == oneFive y,
   zeroFive x == zeroOne y, zeroFive x == oneFive y,
   oneFive x == zeroOne y, oneFive x == zeroFive y].count true

theorem atMostOne : ∀ x y : Site, x≠0 → x≠1 → x≠5 → y≠0 → y≠1 → y≠5 →
    x≠y → cross x y ≤ 1 := by decide +kernel

end Model5

namespace Model3
def zeroThreeAlt (c : Site) : Color :=
  [0, 9, 10, 0, 12, 0, 13, 8, 6, 16, 15, 5, 14, 1, 4, 2, 11, 7][c.val]?.getD 0
def oneThreeAlt (c : Site) : Color :=
  [9, 0, 16, 0, 15, 14, 8, 2, 10, 5, 7, 1, 6, 0, 12, 13, 3, 11][c.val]?.getD 0

theorem local03 : Row 0 3 zeroThreeAlt := by unfold Row; constructor <;> decide +kernel
theorem local13 : Row 1 3 oneThreeAlt := by unfold Row; constructor <;> decide +kernel
theorem cap03 : Cap 0 3 zeroThreeAlt := by decide +kernel
theorem cap13 : Cap 1 3 oneThreeAlt := by decide +kernel

theorem joint013 : Joint 0 1 3 zeroOne zeroThreeAlt := by decide +kernel
theorem joint103 : Joint 1 0 3 zeroOne oneThreeAlt := by decide +kernel
theorem joint301 : Joint 3 0 1 zeroThreeAlt oneThreeAlt := by decide +kernel

theorem exact013 : countIn 0 1 3 zeroOne = 2 ∧ countIn 0 3 1 zeroThreeAlt = 1 ∧
    countIn 1 3 0 oneThreeAlt = 0 := by decide +kernel

def cross (x y : Site) : Nat :=
  [zeroOne x == zeroThreeAlt y, zeroOne x == oneThreeAlt y,
   zeroThreeAlt x == zeroOne y, zeroThreeAlt x == oneThreeAlt y,
   oneThreeAlt x == zeroOne y, oneThreeAlt x == zeroThreeAlt y].count true

theorem atMostOne : ∀ x y : Site, x≠0 → x≠1 → x≠3 → y≠0 → y≠1 → y≠3 →
    x≠y → cross x y ≤ 1 := by decide +kernel

end Model3

namespace Progression
def mid (a b : Site) := mate (label a b) inf

theorem regular : ∀ a b : Site, a≠inf → b≠inf → a≠b →
    mid a b ≠ a ∧ mid a b ≠ b ∧ mid a b ≠ inf := by decide +kernel

-- For finite x, x+a=m+d and a+b=2m imply m+x=b+d.
theorem parallel : ∀ a b x : Site, a≠inf → b≠inf → a≠b → x≠inf → x≠b →
    label (mid a b) x = label b (mate (label x a) (mid a b)) := by decide +kernel

theorem forbid {a b : Site} (ha : a≠inf) (hb : b≠inf) (ab : a≠b)
    {f : Site → Color} (row : Row (mid a b) b f) (x : Site)
    (xm : x≠mid a b) (xb : x≠b) (xa : x≠a) : mate (f x) x ≠ a := by
  intro hit
  let m := mid a b
  have eq : label x a = f x := by rw [← hit]; exact (factors _ _).2.2
  obtain ⟨ma,mb,mi⟩ := regular a b ha hb ab
  by_cases xi : x=inf
  · have u := ((row.2 x a xm xb ma.symm ab xa).2 (Or.inr (Or.inr eq.symm))).2.2.2.2.1
    apply u
    rw [xi,symmetry b a,symmetry (mid a b) inf]
    exact (factors (label a b) inf).2.2
  let d := mate (f x) m
  have dm : d≠m := (factors _ _).1
  have col : label m d=f x := (factors _ _).2.2
  have db : d≠b := by
    intro e
    rw [e] at col
    exact (row.1 x xm xb).1 col.symm
  have dx : d≠x := by
    intro e
    rw [e] at col
    exact (row.1 x xm xb).2.1 col.symm
  have u := ((row.2 x d xm xb dm db dx.symm).2 (Or.inl col.symm)).2.2.2.2.1
  apply u
  unfold d m
  rw [← eq]
  exact parallel a b x ha hb ab xi xb

theorem noEnd {a b : Site} (ha : a≠inf) (hb : b≠inf) (ab : a≠b)
    {f : Site → Color} (row : Row (mid a b) b f) : countIn (mid a b) b a f = 0 := by
  unfold countIn
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro x _
  simp
  exact forbid ha hb ab row x

theorem forced {a b : Site} (ha : a≠inf) (hb : b≠inf) (ab : a≠b)
    {f g h : Site → Color} (rg : Row (mid a b) b g) (rh : Row (mid a b) a h)
    (bal : countIn a b (mid a b) f + countIn (mid a b) b a g +
      countIn (mid a b) a b h = 3) : countIn a b (mid a b) f = 3 := by
  have e : mid b a = mid a b := by unfold mid; rw [symmetry b a]
  have z := noEnd ha hb ab rg
  have v := noEnd hb ha ab.symm (f:=h) (by rw [e]; exact rh)
  rw [e] at v
  omega

-- Completion of a finite edge at its midpoint requires two further rows.
def CanClose (a b : Site) (f : Site → Color) :=
  ∃ g h, Row (mid a b) b g ∧ Row (mid a b) a h ∧
    countIn a b (mid a b) f + countIn (mid a b) b a g + countIn (mid a b) a b h = 3

theorem obstruction (a b : Site) (ha : a≠inf) (hb : b≠inf) (ab : a≠b)
    (f : Site → Color) (low : countIn a b (mid a b) f ≠ 3) : ¬ CanClose a b f := by
  rintro ⟨g,h,u,v,w⟩
  exact low (forced ha hb ab u v w)

theorem lost019 : ¬ CanClose 1 9 oneNine :=
  obstruction 1 9 (by decide) (by decide) (by decide) _ (by decide +kernel)
theorem lost015 : ¬ CanClose 0 5 Model5.zeroFive :=
  obstruction 0 5 (by decide) (by decide) (by decide) _ (by decide +kernel)
theorem lost013 : ¬ CanClose 0 3 Model3.zeroThreeAlt :=
  obstruction 0 3 (by decide) (by decide) (by decide) _ (by decide +kernel)

#print axioms forced
#print axioms lost019
#print axioms lost015
#print axioms lost013
end Progression
namespace SixRows
open Progression
def r01 (x : Site) : Color := [0, 0, 11, 10, 8, 12, 15, 16, 14, 5, 6, 9, 3, 2, 0, 13, 4, 7][x.val]?.getD 0
theorem checkr01 : Row 0 1 r01 := by unfold Row; constructor <;> decide +kernel
theorem capr01 : Cap 0 1 r01 := by decide +kernel
theorem midr01 : countIn 0 1 (mid 0 1) r01 = 3 := by decide +kernel
def r03 (x : Site) : Color := [0, 10, 12, 0, 14, 4, 1, 15, 0, 7, 8, 6, 16, 5, 13, 11, 9, 2][x.val]?.getD 0
theorem checkr03 : Row 0 3 r03 := by unfold Row; constructor <;> decide +kernel
theorem capr03 : Cap 0 3 r03 := by decide +kernel
theorem midr03 : countIn 0 3 (mid 0 3) r03 = 3 := by decide +kernel
def r05 (x : Site) : Color := [0, 12, 0, 4, 15, 0, 2, 10, 6, 8, 16, 3, 11, 7, 1, 14, 13, 9][x.val]?.getD 0
theorem checkr05 : Row 0 5 r05 := by unfold Row; constructor <;> decide +kernel
theorem capr05 : Cap 0 5 r05 := by decide +kernel
theorem midr05 : countIn 0 5 (mid 0 5) r05 = 3 := by decide +kernel
def r13 (x : Site) : Color := [10, 0, 9, 0, 15, 7, 12, 13, 8, 6, 2, 1, 14, 3, 11, 0, 5, 16][x.val]?.getD 0
theorem checkr13 : Row 1 3 r13 := by unfold Row; constructor <;> decide +kernel
theorem capr13 : Cap 1 3 r13 := by decide +kernel
theorem midr13 : countIn 1 3 (mid 1 3) r13 = 3 := by decide +kernel
def r15 (x : Site) : Color := [12, 0, 2, 7, 16, 0, 13, 9, 10, 11, 8, 14, 15, 0, 4, 1, 3, 5][x.val]?.getD 0
theorem checkr15 : Row 1 5 r15 := by unfold Row; constructor <;> decide +kernel
theorem capr15 : Cap 1 5 r15 := by decide +kernel
theorem midr15 : countIn 1 5 (mid 1 5) r15 = 3 := by decide +kernel
def r35 (x : Site) : Color := [4, 7, 13, 0, 2, 0, 3, 11, 16, 1, 14, 9, 12, 6, 5, 10, 15, 0][x.val]?.getD 0
theorem checkr35 : Row 3 5 r35 := by unfold Row; constructor <;> decide +kernel
theorem capr35 : Cap 3 5 r35 := by decide +kernel
theorem midr35 : countIn 3 5 (mid 3 5) r35 = 3 := by decide +kernel

def coincidences (f g h : Site → Color) (x y : Site) : Nat :=
  [f x == g y, f x == h y, g x == f y, g x == h y,
    h x == f y, h x == g y].count true

theorem agree013 : Joint 0 1 3 r01 r03 := by decide +kernel
theorem agree103 : Joint 1 0 3 r01 r13 := by decide +kernel
theorem agree301 : Joint 3 0 1 r03 r13 := by decide +kernel
theorem counts013 : countIn 0 1 3 r01 = 1 ∧ countIn 0 3 1 r03 = 1 ∧ countIn 1 3 0 r13 = 1 := by decide +kernel
theorem clash013 : coincidences r01 r03 r13 4 8 = 2 := by decide +kernel
theorem agree015 : Joint 0 1 5 r01 r05 := by decide +kernel
theorem agree105 : Joint 1 0 5 r01 r15 := by decide +kernel
theorem agree501 : Joint 5 0 1 r05 r15 := by decide +kernel
theorem counts015 : countIn 0 1 5 r01 = 1 ∧ countIn 0 5 1 r05 = 1 ∧ countIn 1 5 0 r15 = 1 := by decide +kernel
theorem clash015 : coincidences r01 r05 r15 2 13 = 2 := by decide +kernel
theorem agree035 : Joint 0 3 5 r03 r05 := by decide +kernel
theorem agree305 : Joint 3 0 5 r03 r35 := by decide +kernel
theorem agree503 : Joint 5 0 3 r05 r35 := by decide +kernel
theorem counts035 : countIn 0 3 5 r03 = 0 ∧ countIn 0 5 3 r05 = 1 ∧ countIn 3 5 0 r35 = 2 := by decide +kernel
theorem clash035 : coincidences r03 r05 r35 7 15 = 2 := by decide +kernel
theorem agree135 : Joint 1 3 5 r13 r15 := by decide +kernel
theorem agree315 : Joint 3 1 5 r13 r35 := by decide +kernel
theorem agree513 : Joint 5 1 3 r15 r35 := by decide +kernel
theorem counts135 : countIn 1 3 5 r13 = 0 ∧ countIn 1 5 3 r15 = 3 ∧ countIn 3 5 1 r35 = 0 := by decide +kernel
theorem clash135 : coincidences r13 r15 r35 2 7 = 2 := by decide +kernel

-- The ten known triangles on 0,1,3,5,x have exactly nine colors.
theorem oneCollision : ∀ x : Site, x≠0 → x≠1 → x≠3 → x≠5 →
    [r01 3,r01 5,r03 5,r13 5,r01 x,r03 x,r05 x,r13 x,r15 x,r35 x].eraseDups.length = 9 :=
  by decide +kernel

theorem internalBlock :
    [points 0 1 3 5 r01, points 0 1 5 3 r01,
      points 0 3 5 1 r03, points 1 3 5 0 r13].count true = 1 := by decide +kernel
theorem tripleClash : coincidences r01 r03 r13 14 15 = 3 ∧
    r01 14 = r13 15 ∧ r03 14 = r01 15 ∧ r13 14 = r03 15 := by decide +kernel

theorem midpointData :
    mid 1 9 = 5 ∧ countIn 1 9 5 oneNine = 2 ∧
    mid 0 5 = 11 ∧ countIn 0 5 11 Model5.zeroFive = 0 ∧
    mid 0 3 = 10 ∧ countIn 0 3 10 Model3.zeroThreeAlt = 0 := by decide +kernel

#print axioms tripleClash
#print axioms oneCollision
#print axioms internalBlock

-- A charge is required on a four-set without equal opposite labels.
abbrev Live (x : Site) :=
  label 0 1 ≠ label 3 x ∧ label 0 3 ≠ label 1 x ∧ label 0 x ≠ label 1 3

def Cover013 (f g h : Site → Color) :=
  ∀ x : Site, x≠0 → x≠1 → x≠3 → Live x →
    points 0 1 3 x f ∨ points 0 1 x 3 f ∨ points 0 3 x 1 g ∨ points 1 3 x 0 h

def Out (x : Site) := x≠0 ∧ x≠1 ∧ x≠3 ∧ x≠5
def Passed (f g h : Site → Color) :=
  ∀ x y, Out x → Out y → x≠y → coincidences f g h x y ≤ 1

abbrev need (x : Site) :=
  x≠0 ∧ x≠1 ∧ x≠3 ∧ Live x ∧
  points 0 1 3 x r01 = false ∧ points 0 3 x 1 r03 = false ∧ points 1 3 x 0 r13 = false

theorem data : need 12 ∧ need 14 ∧ need 16 := by decide +kernel

theorem forcedEntry {f : Site → Color} (shared : f 3 = r03 1)
    (cov : Cover013 f r03 r13) {x : Site} (e : need x) :
    f x = 3 ∨ f x = 4 ∨ f x = label x 3 := by
  obtain ⟨i,j,k,l,p,q,r⟩ := e
  have v := cov x i j k l
  have t : f 3 = r01 3 := shared
  have z : points 0 1 3 x f = points 0 1 3 x r01 := by unfold points; rw [t]
  rw [z,p,q,r] at v
  have w : points 0 1 x 3 f := by simp at v; exact v
  simp [points] at w
  rw [or_assoc] at w; exact w

theorem out16 {f : Site → Color} (row : Row 0 1 f) : f 16 ≠ label 16 3 := by
  intro e
  have k := (row.2 16 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
    (Or.inl (show f 16 = label 0 2 from e))
  exact k.2.2.2.1 (by decide)

theorem noCompletion (f : Site → Color) (row : Row 0 1 f) (shared : f 3 = r03 1)
    (cov : Cover013 f r03 r13)
    (a : coincidences f r03 r13 12 4 ≤ 1) (b : coincidences f r03 r13 14 15 ≤ 1) :
    False := by
  have p := forcedEntry shared cov data.1
  have q := forcedEntry shared cov data.2.1
  have r := forcedEntry shared cov data.2.2
  have n12 : f 12 ≠ label 12 3 := by
    intro e
    unfold coincidences at a
    rw [e] at a
    generalize f 4 = z at a
    revert a
    revert z
    decide +kernel
  have n14 : f 14 ≠ label 14 3 := by
    intro e
    unfold coincidences at b
    rw [e] at b
    generalize f 15 = z at b
    revert b
    revert z
    decide +kernel
  have n16 := out16 row
  have v := (row.2 12 14 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have w := (row.2 12 16 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have z := (row.2 14 16 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  grind

theorem noRepair (f : Site → Color) (row : Row 0 1 f) (shared : f 3 = r03 1)
    (cov : Cover013 f r03 r13) : ¬ Passed f r03 r13 := by
  intro h
  exact noCompletion f row shared cov
    (h 12 4 (by unfold Out; decide) (by unfold Out; decide) (by decide))
    (h 14 15 (by unfold Out; decide) (by unfold Out; decide) (by decide))

theorem oldCover : Cover013 r01 r03 r13 := by unfold Cover013; decide +kernel

#print axioms noRepair

-- Necessary pointwise consequences of Row and of a prescribed weight.
abbrev admissible (a b x : Site) (r : Color) :=
  r ≠ label a b ∧ r ≠ label a x ∧ r ≠ label b x ∧
  ∀ d : Site, d≠a → d≠b → x≠d →
    (r = label a d ∨ r = label b d ∨ r = label x d) →
    label a b ≠ label x d ∧ label a x ≠ label b d ∧ label a d ≠ label b x

theorem legal {a b x : Site} {f : Site → Color} (p : Row a b f) (xa : x≠a) (xb : x≠b) :
    admissible a b x (f x) := by
  obtain ⟨i,j,k⟩ := p.1 x xa xb
  exact ⟨i,j,k,fun d da db xd e => ((p.2 x d xa xb da db xd).2 e).2.2.2⟩

-- Evaluate the four possible charged targets on abcx.
abbrev prescribed (a b c x : Site) (f g h : Site → Color) :=
  [points a b c x f,points a b x c f,points a c x b g,points b c x a h].count true =
  if label a b = label c x ∨ label a c = label b x ∨ label a x = label b c then 0 else 1

theorem no05 (f : Site → Color) (row : Row 0 5 f)
    (j : f 1 = r01 5) (k : f 3 = r03 5)
    (u : prescribed 0 5 1 7 f r01 r15) (v : prescribed 0 5 3 7 f r03 r35)
    (p : Passed f r03 r35) : False := by
  have t := legal (x:=7) row (by decide) (by decide)
  have w := p 7 15 (by unfold Out; decide) (by unfold Out; decide) (by decide)
  unfold prescribed points at u v
  rw [j] at u
  rw [k] at v
  unfold coincidences at w
  generalize f 7 = r at t u v w
  generalize f 15 = s at w
  revert t u v w
  revert r s
  decide +kernel

theorem no15 (f : Site → Color) (row : Row 1 5 f) (j : f 0 = r01 5)
    (k : f 3 = r13 5)
    (u : prescribed 1 5 0 2 f r01 r05) (v : prescribed 1 5 3 13 f r13 r35)
    (a : f 13 ≠ r13 13) (b : f 13 ≠ r05 13)
    (p : Passed f r01 r05) : False := by
  have first : f 2 = 2 := by
    have t := legal (x:=2) row (by decide) (by decide)
    have w := p 2 14 (by unfold Out; decide) (by unfold Out; decide) (by decide)
    unfold prescribed points at u
    rw [j] at u
    unfold coincidences at w
    generalize f 2 = r at t u w ⊢
    generalize f 14 = s at w
    revert t u w
    revert r s
    decide +kernel
  have e := (row.2 13 0 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have d := (row.2 13 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  rw [j] at e
  rw [first] at d
  have t := legal (x:=13) row (by decide) (by decide)
  have w := p 13 17 (by unfold Out; decide) (by unfold Out; decide) (by decide)
  have z := p 2 13 (by unfold Out; decide) (by unfold Out; decide) (by decide)
  unfold prescribed points at v
  rw [k] at v
  unfold coincidences at w z
  rw [first] at z
  generalize f 13 = r at t v w z a b d e
  generalize f 17 = s at w
  revert t v w z a b d e
  revert r s
  decide +kernel

#print axioms no05
#print axioms no15

-- Only necessary conditions are used. The order of the three rows in a
-- Passed test permutes its six comparisons. The two unused entries of
-- each row can be set to zero as in the original tables.
abbrev R := Site → Color

structure Tests (a b c d e f : R) : Prop where
  row01 : Row 0 1 a
  row05 : Row 0 5 c
  row15 : Row 1 5 e
  share013 : a 3 = b 1
  share015 : c 1 = a 5
  share035 : c 3 = b 5
  share105 : e 0 = a 5
  share135 : e 3 = d 5
  distinct1 : e 13 ≠ d 13
  distinct5 : e 13 ≠ c 13
  cover : Cover013 a b d
  w1 : prescribed 0 5 1 7 c a e
  w2 : prescribed 0 5 3 7 c b f
  w3 : prescribed 1 5 0 2 e a c
  w4 : prescribed 1 5 3 13 e d f
  pass013 : Passed a b d
  pass015 : Passed e a c
  pass035 : Passed c b f
  pass135 : Passed d e f

open Classical in
theorem atLeastThree {a b c d e f : R} (t : Tests a b c d e f) :
    (if a = r01 then 0 else 1 : Nat) +
    (if b = r03 then 0 else 1) + (if c = r05 then 0 else 1) +
    (if d = r13 then 0 else 1) + (if e = r15 then 0 else 1) +
    (if f = r35 then 0 else 1) ≥ 3 := by
  have p : ¬ (b=r03 ∧ d=r13) := by
    rintro ⟨rfl,rfl⟩
    exact noRepair a t.row01 t.share013 t.cover t.pass013
  have q : ¬ (a=r01 ∧ b=r03 ∧ e=r15 ∧ f=r35) := by
    rintro ⟨rfl,rfl,rfl,rfl⟩
    exact no05 c t.row05 t.share015 t.share035 t.w1 t.w2 t.pass035
  have r : ¬ (a=r01 ∧ c=r05 ∧ d=r13 ∧ f=r35) := by
    rintro ⟨rfl,rfl,rfl,rfl⟩
    exact no15 e t.row15 t.share105 t.share135 t.w3 t.w4 t.distinct1 t.distinct5 t.pass015
  have j : ¬ (a=r01 ∧ c=r05 ∧ e=r15) := by
    rintro ⟨rfl,rfl,rfl⟩
    exact absurd (t.pass015 2 13 (by unfold Out; decide) (by unfold Out; decide) (by decide))
      (show ¬coincidences r15 r01 r05 2 13 ≤ 1 by decide +kernel)
  have k : ¬ (b=r03 ∧ c=r05 ∧ f=r35) := by
    rintro ⟨rfl,rfl,rfl⟩
    exact absurd (t.pass035 7 15 (by unfold Out; decide) (by unfold Out; decide) (by decide))
      (show ¬coincidences r05 r03 r35 7 15 ≤ 1 by decide +kernel)
  have l : ¬ (d=r13 ∧ e=r15 ∧ f=r35) := by
    rintro ⟨rfl,rfl,rfl⟩
    exact absurd (t.pass135 2 7 (by unfold Out; decide) (by unfold Out; decide) (by decide))
      (show ¬coincidences r13 r15 r35 2 7 ≤ 1 by decide +kernel)
  clear t
  grind

#print axioms atLeastThree
end SixRows
end Round18
