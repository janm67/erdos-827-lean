import Std
namespace Sites827.AnchorEight
open Lean.Grind
set_option maxHeartbeats 1500000

inductive Site (K : Type) where
  | small (t : K)
  | large (t : K)
  | outside
open Site

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]

-- s is the minimum minority squared norm. The link edge consists of
-- the other two vertices of a triangle at the chosen site.
def valid (s : K) : Site K → Site K → Prop
  | small x, small y => 2 ≤ s+x+y
  | small x, large y | large y, small x => y ≤ s+x
  | small x, outside | outside, small x => s ≤ x
  | large x, large y => x ≤ 1 ∧ y ≤ 1
  | large x, outside | outside, large x => x ≤ 1
  | outside, outside => True

def weight (s : K) : Site K → K
  | small x => s+x-1
  | large x => 1-x
  | outside => 1-2*s

theorem edge (s : K) (lo : 0 ≤ s) (hi : 2*s ≤ 1)
    (x y : Site K) (v : valid s x y) : 0 ≤ weight s x + weight s y := by
  cases x <;> cases y <;> simp only [valid,weight] at * <;> grind

def total {α : Type} (f : α → K) : List α → K
  | [] => 0
  | x::xs => f x + total f xs

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem perm {α : Type} (f : α → K) {xs ys : List α} (e : xs.Perm ys) :
    total f xs = total f ys := by
  induction e with
  | nil => rfl
  | cons _ _ ih => simp only [total,ih]
  | swap => simp only [total]; grind
  | trans _ _ i j => exact i.trans j

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem append {α : Type} (f : α → K) (xs ys : List α) :
    total f (xs ++ ys) = total f xs + total f ys := by
  induction xs with
  | nil => simp only [List.nil_append,total]; grind
  | cons x xs ih => simp only [List.cons_append,total,ih]; grind

def ends (es : List (Site K × Site K)) := es.flatMap (fun e => [e.1,e.2])

theorem twice (s : K) (lo : 0 ≤ s) (hi : 2*s ≤ 1) (xs : List (Site K))
    (es : List (Site K × Site K)) (cover : (ends es).Perm (xs ++ xs))
    (ok : ∀ e ∈ es, valid s e.1 e.2) : 0 ≤ total (weight s) xs := by
  have t (l : List (Site K × Site K)) (h : ∀ e ∈ l, valid s e.1 e.2) :
      0 ≤ total (weight s) (ends l) := by
    induction l with
    | nil => simp only [ends,List.flatMap_nil,total]; grind
    | cons e l ih =>
      have := ih (fun i m => h i (List.mem_cons_of_mem _ m))
      have := edge s lo hi _ _ (h e (by simp))
      change 0 ≤ total (weight s) (e.1 :: e.2 :: ends l)
      rw [total,total]
      grind
  have z := t es ok
  rw [perm _ cover,append] at z
  grind

def neighbors (xs ys : List K) :=
  xs.map Site.small ++ ys.map Site.large ++ [outside,outside,outside]

def count : Nat → K
  | 0 => 0
  | n+1 => count n + 1

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sumSmall (s : K) (xs : List K) :
    total (weight s) (xs.map Site.small) = total id xs + (count xs.length : K)*(s-1) := by
  induction xs with
  | nil => simp only [List.length_nil,List.map_nil,count,total]; grind
  | cons x xs ih =>
    simp only [List.map_cons,total,weight,ih,List.length_cons,count,id]
    grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sumLarge (s : K) (ys : List K) :
    total (weight s) (ys.map Site.large) = total (fun y => 1-y) ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp only [List.map_cons,total,weight,ih]

theorem minSum (s : K) (xs : List K) (h : ∀ x ∈ xs, s ≤ x) :
    (count xs.length : K)*s ≤ total id xs := by
  induction xs with
  | nil => simp only [List.length_nil,count,total]; grind
  | cons x xs ih =>
    have := ih (fun y m => h y (List.mem_cons_of_mem _ m))
    have := h x (by simp)
    simp only [List.length_cons,total,count,id]
    grind

theorem exclude (s : K) (xs ys : List K) (sz : xs.length=7)
    (lo : 0 ≤ s) (mn : ∀ x ∈ xs, s ≤ x) (cap : ∀ y ∈ ys, y ≤ 1)
    (es : List (Site K × Site K))
    (cover : (ends es).Perm (neighbors xs ys ++ neighbors xs ys))
    (ok : ∀ e ∈ es, valid s e.1 e.2)
    (A M B C W : K) (bound : B ≤ 102)
    (sides : 3*(A+M)+B=34*33) (cross : 2*M+C=2*(8*26))
    (energy : 6*A < 2*W+3*C)
    (radial : W ≤ 18*(26-total (fun y => 1-y) ys-(s+total id xs))) :
    False := by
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
  rw [sz] at m
  simp only [count] at m
  have hi : 2*s ≤ 1 := by grind
  have t := twice s lo hi _ es cover ok
  rw [neighbors,append,append,sumSmall,sumLarge,sz] at t
  simp only [total,weight,count] at t
  grind

-- The squared-side sum threshold for an acute triangle at this scale is 6.
theorem acutePair (p q x y u v : K)
    (acute : 6 < (p-x)^2+(q-y)^2+(p-u)^2+(q-v)^2+(x-u)^2+(y-v)^2) :
    2 ≤ (p^2+q^2)+(x^2+y^2)+(u^2+v^2) := by
  have := OrderedRing.sq_nonneg (a:=p+x+u)
  have := OrderedRing.sq_nonneg (a:=q+y+v)
  grind

theorem mixedPair (p q x y u v : K)
    (obtuse : (p-u)*(x-u)+(q-v)*(y-v) < 0) :
    u^2+v^2 ≤ (p^2+q^2)+(x^2+y^2) := by
  have := OrderedRing.sq_nonneg (a:=p+x-u)
  have := OrderedRing.sq_nonneg (a:=q+y-v)
  grind

#print axioms acutePair
#print axioms mixedPair
#print axioms exclude
end Sites827.AnchorEight
