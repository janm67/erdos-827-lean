import FanPolynomial

/- Algebraic steps of the normalized corner argument. -/
namespace Sites827.Rect.Internal.Corner
open Plane827 HullLoss827 Lean.Grind
noncomputable section
set_option maxHeartbeats 1500000
variable {K : Type} [Field K]

def lift (x y : K) := x^2-y^2-x

theorem projection {a b c d e f x y : K} (hy : y ≠ 0)
    (h : a*lift x y + (b*x+c)*y = 0)
    (k : d*lift x y + (e*x+f)*y = 0) :
    (a*e-d*b)*x = d*c-a*f := by
  have eq : ((a*e-d*b)*x-(d*c-a*f))*y =
      a*(d*lift x y + (e*x+f)*y) - d*(a*lift x y + (b*x+c)*y) := by grind
  rw [h,k] at eq
  grind

theorem recover {p q r u v w y : K}
    (h : p*y^2+q*y+r = 0) (k : u*y^2+v*y+w = 0) :
    (p*v-u*q)*y = u*r-p*w := by
  have eq : (p*v-u*q)*y-(u*r-p*w) =
      p*(u*y^2+v*y+w)-u*(p*y^2+q*y+r) := by grind
  rw [h,k] at eq
  grind

theorem otherRoot {p q r y t : K} (h : p*y^2+q*y+r = 0)
    (s : p*(t+y) = -q) : p*t^2+q*t+r = 0 := by
  have eq : p*t^2+q*t+r = (p*(t+y)+q)*(t-y)+(p*y^2+q*y+r) := by grind
  rw [eq,h,s]
  grind

def chord (x y : K) : Pt K := (x*(x-1)-y^2,(2*x-1)*y)

theorem chordParallel {x y t : K} (h : y*t=x-x^2) :
    det (chord x y) (chord x t) = 0 := by
  have eq : det (chord x y) (chord x t) =
      (2*x-1)*(t-y)*(x^2-x+y*t) := by unfold det chord; grind
  rw [eq,h]
  grind

theorem chordTangent {x y : K} (h : y^2=x-x^2) :
    det (chord x y) (-2*y,2*x-1) = 0 := by
  have eq : det (chord x y) (-2*y,2*x-1) =
      (2*x-1)*(x^2-x+y^2) := by unfold det chord; grind
  rw [eq,h]
  grind

end
end Sites827.Rect.Internal.Corner
