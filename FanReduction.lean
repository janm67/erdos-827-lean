import FanPolynomial

namespace Sites827.Rect.Internal
open Plane827 HullLoss827 Lean.Grind
noncomputable section
set_option maxHeartbeats 1500000
variable {K : Type} [Field K] [IsCharP K 0]

/-- Displacement from the apex to the alternate center on a chord. -/
def alternate (x o : Pt K) : Pt K := (x.1-o.1,x.2-o.2)

theorem alternateSum {a i j k x y o w : Pt K}
    (mid : balanced i j x y) (chord : balanced o w a k) :
    let z := halfSum (shift a i) (shift a j) (shift a k)
    balanced (alternate x o) (alternate y w) z z := by
  unfold balanced at *
  unfold alternate halfSum shift
  grind

theorem radiusGap {u v z : Pt K} {T : K} (mid : balanced u v z z)
    (hu : dot u u = T) (hv : dot v v = T) :
    dot z (shift z u) = 0 ∧ T = dot z z + d u z := by
  unfold balanced at mid
  unfold dot at hu hv
  unfold dot shift d
  grind

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

omit [IsCharP K 0] in
private theorem sqPosOrZero (x : K) : 0 ≤ x*x := by
  by_cases hx : 0 ≤ x
  · exact OrderedRing.mul_nonneg hx hx
  have := OrderedRing.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
  grind

/-- The shared color lies strictly above the off-palette face radius.
The two balance hypotheses come from the rectangle and reflectAt. -/
theorem sharedLarger {a i j k x y o w : Pt K} {T : K}
    (mid : balanced i j x y) (chord : balanced o w a k)
    (ho : on3 a k x o T) (hw : on3 a k y w T) :
    let z := halfSum (shift a i) (shift a j) (shift a k)
    T ≠ dot z z → dot z z < T := by
  intro z ne
  have hu : dot (alternate x o) (alternate x o) = T := by
    have := ho.2.2
    unfold dot alternate
    unfold d at this
    grind
  have hv : dot (alternate y w) (alternate y w) = T := by
    have := hw.2.2
    unfold dot alternate
    unfold d at this
    grind
  have gap : T = dot z z + d (alternate x o) z :=
    (radiusGap (alternateSum mid chord) hu hv).2
  have h := sqPosOrZero ((alternate x o).1-z.1)
  have g := sqPosOrZero ((alternate x o).2-z.2)
  unfold d at gap
  grind

#print axioms sharedLarger
end
end Sites827.Rect.Internal
