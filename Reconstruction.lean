import Std

/- Scalar checks for the simultaneous factor and four-site reconstruction.
   See SideFactors.md for the geometry and the combinatorial reductions. -/
namespace Sites827.Reconstruction
open Lean.Grind
set_option maxHeartbeats 2000000

-- Distinct directions u,v yield distinct first-order factors at the center z.
theorem transverse {K : Type} [Field K]
    (z s w x u v : K) (nz : z ≠ 0) (uv : u ≠ v)
    (f : z^2-w*z+s*u=0) (g : z^2-x*z+s*v=0) :
    (2*z-w)*v - (2*z-x)*u ≠ 0 := by
  intro e
  have h : z^2*(v-u) =
      z*((2*z-w)*v - (2*z-x)*u) - v*(z^2-w*z+s*u) + u*(z^2-x*z+s*v) := by grind
  rw [e,f,g] at h
  grind

theorem nonsquare {K : Type} [Field K] (a b c d k l m : K)
    (n : k ≠ 0) (tr : a*d-c*b ≠ 0)
    (A : k*a*c = l^2) (B : k*(a*d+c*b) = 2*l*m) (C : k*b*d = m^2) :
    False := by
  have h : (k*(a*d-c*b))^2 = (k*(a*d+c*b))^2 - 4*(k*a*c)*(k*b*d) := by grind
  rw [A,B,C] at h
  grind

-- Missing incidences inside a closed set, and across its cut.
theorem closedSizes (m miss : Int) (lo : 4 ≤ m) (small : miss ≤ 30)
    (inside : (12-m)*m*(m-1) ≤ 2*(37-m+miss))
    (outside : 10*m-10 ≤ 2+10*(36-m)) :
    (m=4 ∧ 15 ≤ miss) ∨ (11 ≤ m ∧ m ≤ 18) := by
  by_cases h : m ≤ 10
  · have cases : m=4 ∨ m=5 ∨ m=6 ∨ m=7 ∨ m=8 ∨ m=9 ∨ m=10 := by omega
    rcases cases with c|c|c|c|c|c|c <;> subst m <;> omega
  omega

theorem intersection (m k : Int) (proper : m ≤ 18)
    (sizes : k ≤ 4 ∨ 11 ≤ k)
    (bound : 10*k-10 ≤ 2+10*(m-k-1)+(37-m)) : k ≤ 4 := by omega

-- Seven sets of at least eight, pairwise intersections of size at most one.
theorem sixBlocks (unionSize : Int) (room : unionSize ≤ 34)
    (count : 7*8-21 ≤ unionSize) : False := by omega

-- A linear cover of the pairs on n=9 or 10 points by ≤6 blocks.
-- Two points outside the largest block would need 2*k-1 other blocks.
theorem pairCover (n k : Int) (lo : 9 ≤ n) (hi : n ≤ 10) (k0 : 0 ≤ k)
    (pairs : n*(n-1) ≤ 6*k*(k-1))
    (one : k < n → k+1 ≤ 6) (two : k+2 ≤ n → 2*k ≤ 6) : n ≤ k := by
  by_cases h : k < n
  · have e : n=9 ∨ n=10 := by omega
    have d : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
    rcases e with u|u <;> rcases d with v|v|v|v <;> subst_vars <;> omega
  omega

theorem assigned (m foreign group : Int) (lo : 11 ≤ m) (hi : m ≤ 17)
    (cut : 8*foreign ≤ 36-m) (size : group=m-foreign) (nn : 0 ≤ foreign) :
    8 ≤ group ∧ group ≤ 17 := by omega

theorem groupSize (k : Int) (lo : 8 ≤ k) (cut : k*(11-k) ≤ 6) : 11 ≤ k := by
  by_cases h : k ≤ 10
  · have e : k=8 ∨ k=9 ∨ k=10 := by omega
    rcases e with c|c|c <;> subst k <;> omega
  omega

theorem threeGroups (g : Int) (lo : 36 ≤ 17*g) (hi : 11*g ≤ 36) : g=3 := by omega

theorem sharedFamily (u v w n e : Int) (lo : 12 ≤ n) (cover : n ≤ u+v+w)
    (a : u ≤ 4) (b : v ≤ 4) (c : w ≤ 4)
    (capacity : e ≤ 6) (external : u=4 → v=4 → w=4 → n=u+v+w → 9 ≤ e) : False := by
  omega

-- Two boundary circles on different known pairs cannot coincide, by
-- general position. The algebra of cutting a line by a fixed circle.
theorem cut {K : Type} [Field K] (a b c x y z : K) (na : a ≠ 0)
    (fx : a*x^2+b*x+c=0) (fy : a*y^2+b*y+c=0) (fz : a*z^2+b*z+c=0) :
    x=y ∨ x=z ∨ y=z := by
  have hx : (x-y)*(a*(x+y)+b)=0 := by grind
  have hz : (x-z)*(a*(x+z)+b)=0 := by grind
  grind

#print axioms transverse
#print axioms nonsquare
#print axioms closedSizes
#print axioms cut
end Sites827.Reconstruction
