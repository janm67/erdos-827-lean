import AnchorEight

namespace Sites827.Centers
open Lean.Grind AnchorEight AnchorEight.Site
set_option maxHeartbeats 2000000
section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]

-- Coordinates (p,q), (x,y) of the sites, (u,v) of one center.
-- The other center is the reflection in the midpoint.
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pairIdentity (p q x y u v : K)
    (a : 4*((p-u)^2+(q-v)^2)=3) (b : 4*((x-u)^2+(y-v)^2)=3) :
    4*(u^2+v^2+(p+x-u)^2+(q+y-v)^2)=6+8*(p*x+q*y) := by grind

-- Three convex weights. Applied to contact points for the disk bound,
-- and to vertices of an acute triangle for its circumcenter bound.
theorem convexBound (l m n x y z k : K)
    (lp : 0 ≤ l) (mp : 0 ≤ m) (np : 0 ≤ n) (w : l+m+n=1)
    (a : x ≤ k) (b : y ≤ k) (c : z ≤ k) : l*x+m*y+n*z ≤ k := by
  have := OrderedRing.mul_nonneg lp (show 0 ≤ k-x by grind)
  have := OrderedRing.mul_nonneg mp (show 0 ≤ k-y by grind)
  have := OrderedRing.mul_nonneg np (show 0 ≤ k-z by grind)
  have eq : l*k+m*k+n*k=k := by grind
  grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem weightedDistances (l m n p q x y u v a b : K) (w : l+m+n=1) :
    l*((a-p)^2+(b-q)^2)+m*((a-x)^2+(b-y)^2)+n*((a-u)^2+(b-v)^2) =
    a^2+b^2+l*(p^2+q^2)+m*(x^2+y^2)+n*(u^2+v^2)-
    2*(a*(l*p+m*x+n*u)+b*(l*q+m*y+n*v)) := by grind

-- Count triangles by how many of the 24 selected sites they contain.
-- I sums center norms squared on selected pairs, J is half the sum
-- on cross pairs. F sums squared center norms on selected triples.
theorem upper24 (P R L I J F G H : K)
    (inside : 3*P+R=24*23) (cross : R+L=24*13) (outside : L ≤ 13*12)
    (first : I=3*F+G) (second : J=G+H)
    (acute : 4*F ≤ P) (nonneg : 0 ≤ H) : I-J ≤ 99 := by grind

-- S=(x,y) is the selected vector sum. T=(u,v) is the remaining sum.
theorem lower24 (x y u v V I J : K)
    (inside : 4*I=3*24*23+4*(x^2+y^2-V))
    (cross : 4*J=3*24*13+4*(x*u+y*v))
    (core : V ≤ 24) (outside : u^2+v^2 ≤ 225) :
    399 ≤ 4*(I-J) := by
  have := OrderedRing.sq_nonneg (a:=2*x-u)
  have := OrderedRing.sq_nonneg (a:=2*y-v)
  grind

theorem no24 (P R L I J F G H x y u v V : K)
    (inside : 3*P+R=24*23) (cross : R+L=24*13) (outside : L ≤ 13*12)
    (first : I=3*F+G) (second : J=G+H)
    (acute : 4*F ≤ P) (nonneg : 0 ≤ H)
    (isum : 4*I=3*24*23+4*(x^2+y^2-V))
    (jsum : 4*J=3*24*13+4*(x*u+y*v))
    (core : V ≤ 24) (rest : u^2+v^2 ≤ 225) : False := by
  have := upper24 P R L I J F G H inside cross outside first second acute nonneg
  have := lower24 x y u v V I J isum jsum core rest
  grind

-- With <= 23 of either color in a 33-site core, a >= 10.
theorem energy33 (a b A M B C W E D : K)
    (n : a+b=33) (lo : 10 ≤ a) (ord : a ≤ b) (bound : B ≤ 132)
    (sides : 3*(A+M)+B=33*32) (cross : 2*M+C=2*(a*b))
    (energy : 6*A < 2*W+3*C) (radial : W ≤ (b-a)*(b-D-E)) :
    E+D < 5 := by
  have eq : a*a+3*(a*b)+(b-a)*b=33*33 := by rw [← n]; grind
  have := OrderedRing.mul_nonneg (show 0 ≤ a by grind) (show 0 ≤ a-10 by grind)
  by_cases q : E+D < 5
  · exact q
  have := OrderedRing.mul_nonneg (show 0 ≤ b-a by grind) (show 0 ≤ E+D-5 by grind)
  grind

def neighbors33 (xs ys : List K) :=
  xs.map Site.small ++ ys.map Site.large ++ [outside,outside,outside,outside]

theorem exclude33 (s : K) (xs ys : List K) (a b : K)
    (sz : count xs.length+1=a) (n : a+b=33) (low : 10 ≤ a) (ord : a ≤ b)
    (lo : 0 ≤ s) (mn : ∀ x ∈ xs, s ≤ x) (cap : ∀ y ∈ ys, y ≤ 1)
    (es : List (Site K × Site K))
    (cover : (ends es).Perm (neighbors33 xs ys ++ neighbors33 xs ys))
    (ok : ∀ e ∈ es, valid s e.1 e.2)
    (A M B C W : K) (bound : B ≤ 132)
    (sides : 3*(A+M)+B=33*32) (cross : 2*M+C=2*(a*b))
    (energy : 6*A < 2*W+3*C)
    (radial : W ≤ (b-a)*(b-total (fun y => 1-y) ys-(s+total id xs))) :
    False := by
  have z := energy33 a b A M B C W _ _ n low ord bound sides cross energy radial
  have d : 0 ≤ total (fun y => 1-y) ys := by
    suffices ∀ l : List K, (∀ y ∈ l, y ≤ 1) → 0 ≤ total (fun y => 1-y) l from this ys cap
    intro l
    induction l with
    | nil => simp only [total]; grind
    | cons y l ih =>
      intro h
      have := ih (fun x m => h x (List.mem_cons_of_mem _ m))
      have := h y (by simp)
      rw [total]
      grind
  have m := minSum s xs mn
  have nine : 9 ≤ (count xs.length : K) := by grind
  have := OrderedRing.mul_nonneg (show 0 ≤ (count xs.length : K)-9 by grind) lo
  have hi : 2*s ≤ 1 := by grind
  have t := twice s lo hi _ es cover ok
  rw [neighbors33,append,append,sumSmall,sumLarge] at t
  simp only [total,weight] at t
  have := OrderedRing.mul_nonneg (show 0 ≤ (count xs.length : K)-9 by grind)
    (show 0 ≤ 1-s by grind)
  grind
end
#print axioms pairIdentity
#print axioms convexBound
#print axioms weightedDistances
#print axioms no24
#print axioms exclude33
end Sites827.Centers
