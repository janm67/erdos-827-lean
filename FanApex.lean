import FanPolynomial

namespace Sites827.Rect.Internal
open Plane827 HullLoss827 Lean.Grind
noncomputable section
set_option maxHeartbeats 3000000
variable {K : Type} [Field K] [IsCharP K 0] (S : Config K)

def focusProd (a x y : Pt K) := prod (shift a x) (shift a y)

omit [IsCharP K 0] in
theorem focusEq (a i x y : Pt K) :
    pairEq a i x y ↔ det (focusProd a x y) (focusProd i x y) = 0 := by
  unfold pairEq det focusProd prod shift dotAt area
  grind

theorem linkOfPair {i j x y : V} (gx : Config.good i j x) (gy : Config.good i j y)
    (h : pairEq (S.pt i) (S.pt j) (S.pt x) (S.pt y)) : link S x y i j := by
  have nz (t : V) (g : Config.good i j t) : area (S.pt i) (S.pt j) (S.pt t) ≠ 0 := by
    have := S.general i j t g.1 g.2.1 g.2.2
    unfold noncol at this
    unfold area
    grind
  have := nz x gx
  have := nz y gy
  have e : cotS (S.pt i) (S.pt j) (S.pt x) = -cotS (S.pt i) (S.pt j) (S.pt y) := by
    unfold pairEq at h
    unfold cotS
    grind
  have hx := cotMetric S ((S.spec ..).mpr ⟨gx,rfl⟩)
  have hy := cotMetric S ((S.spec ..).mpr ⟨gy,rfl⟩)
  unfold Config.cot at hx hy
  rw [e] at hx
  exact ⟨_,(S.spec ..).mpr ⟨gx,rfl⟩,(S.spec ..).mpr ⟨gy,by grind⟩⟩

theorem sharedPartners {a i j x y : V} (xy : x ≠ y)
    (gx : Config.good i j x) (gy : Config.good i j y)
    (h : link S x y a i) (k : link S x y a j) : link S x y i j := by
  have f := (focusEq ..).mp (pairOfLink S xy h)
  have g := (focusEq ..).mp (pairOfLink S xy k)
  apply linkOfPair S gx gy
  apply (focusEq ..).mpr
  refine along ?_ f g
  obtain ⟨r,m,n⟩ := h
  have ax := S.sep a x ((S.spec ..).mp m).1.2.1
  have ay := S.sep a y ((S.spec ..).mp n).1.2.1
  let u := focusProd (S.pt a) (S.pt x) (S.pt y)
  have e : u.1^2 + u.2^2 = d (S.pt a) (S.pt x)*d (S.pt a) (S.pt y) := by
    unfold u focusProd prod shift d
    grind
  rw [e]; grind

namespace Apex
variable {K : Type} [Field K]
structure Row (K : Type) where
  u : K
  v : K
  x : K
  y : K
  t : K

def test (i j k : Pt K) : Row K :=
  let c := focusProd i j k
  ⟨c.2, -c.1, det (-j.1-k.1,-j.2-k.2) c,
    det (j.2+k.2,-j.1-k.1) c, det (prod j k) c⟩

def Holds (r : Row K) (z : Pt K) :=
  r.t = -(r.u*(z.1^2-z.2^2) + r.v*(2*z.1*z.2) + r.x*z.1 + r.y*z.2)

theorem linearize (a i j k : Pt K) : pairEq a i j k ↔ Holds (test i j k) a := by
  rw [focusEq]
  unfold Holds test focusProd det prod shift
  grind

def minor (a b c d : Row K) (f g h l : Row K → K) :=
  let p := fun (i j : Row K → K) => i a*j b-j a*i b
  let q := fun (i j : Row K → K) => i c*j d-j c*i d
  p f g*q h l - p f h*q g l + p f l*q g h +
    p h l*q f g - p g l*q f h + p g h*q f l

open Row
def cof (a b c d : Row K) : Row K :=
  ⟨minor a b c d v x y t, -minor a b c d u x y t,
   minor a b c d u v y t, -minor a b c d u v x t, minor a b c d u v x y⟩

theorem cramer (a b c d : Row K) (U V X Y : K)
    (ha : a.t = -(a.u*U+a.v*V+a.x*X+a.y*Y))
    (hb : b.t = -(b.u*U+b.v*V+b.x*X+b.y*Y))
    (hc : c.t = -(c.u*U+c.v*V+c.x*X+c.y*Y))
    (hd : d.t = -(d.u*U+d.v*V+d.x*X+d.y*Y)) :
    let w := cof a b c d
    w.u = w.t*U ∧ w.v = w.t*V ∧ w.x = w.t*X ∧ w.y = w.t*Y := by
  dsimp [cof, minor]
  rw [ha,hb,hc,hd]
  exact ⟨by grind only, by grind only, by grind only, by grind only⟩

def consistent (w : Row K) := w.u*w.t = w.x^2-w.y^2 ∧ w.v*w.t = 2*w.x*w.y

theorem eliminate {a b c d : Row K} {z : Pt K}
    (ha : Holds a z) (hb : Holds b z) (hc : Holds c z) (hd : Holds d z) :
    consistent (cof a b c d) := by
  obtain ⟨h,i,j,k⟩ := cramer a b c d _ _ _ _ ha hb hc hd
  unfold consistent
  rw [h,i,j,k]
  grind

theorem unique {a b c d : Row K} {z w : Pt K} (nz : (cof a b c d).t ≠ 0)
    (ha : Holds a z) (hb : Holds b z) (hc : Holds c z) (hd : Holds d z)
    (ia : Holds a w) (ib : Holds b w) (ic : Holds c w) (id : Holds d w) :
    z = w := by
  obtain ⟨_,_,p,q⟩ := cramer a b c d _ _ _ _ ha hb hc hd
  obtain ⟨_,_,r,s⟩ := cramer a b c d _ _ _ _ ia ib ic id
  apply Prod.ext <;> grind

end Apex

open Sites827.Rect.Internal.Apex in
theorem fourLinks {a i j k l b c e f g h m n : V}
    (bc : b ≠ c) (ef : e ≠ f) (gh : g ≠ h) (mn : m ≠ n)
    (hi : link S b c a i) (hj : link S e f a j)
    (hk : link S g h a k) (hl : link S m n a l) :
    consistent (cof (test (S.pt i) (S.pt b) (S.pt c))
      (test (S.pt j) (S.pt e) (S.pt f)) (test (S.pt k) (S.pt g) (S.pt h))
      (test (S.pt l) (S.pt m) (S.pt n))) :=
  eliminate ((linearize ..).mp (pairOfLink S bc hi)) ((linearize ..).mp (pairOfLink S ef hj))
    ((linearize ..).mp (pairOfLink S gh hk)) ((linearize ..).mp (pairOfLink S mn hl))

#print axioms sharedPartners
#print axioms fourLinks
#print axioms Apex.unique
end
end Sites827.Rect.Internal
