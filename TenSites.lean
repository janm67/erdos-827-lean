import Std

/- Kernel checks for TenSites.md. Only Std is required. -/
namespace TenSites
open Lean.Grind
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

section
variable {K : Type} [Field K]

-- In the chart (a,u) with a*u=1.
def dist2 (a u b v : K) := (a-b)^2+(u-v)^2
def area (a u b v c w : K) := (b-a)*(w-u)-(c-a)*(v-u)
def F (x y z : K) := (1+x*y)*(1+y*z)*(1+z*x)/(x*y*z)

theorem chord (a u b v : K) (p : a*u=1) (q : b*v=1) :
    dist2 a u b v * (a*b)^2 = (a-b)^2*(1+a^2*b^2) := by
  have eq : (u-v)*(a*b)=b-a := by grind
  unfold dist2
  have := congrArg (fun x : K => x^2) eq
  grind

theorem areaIdentity (a u b v c w : K) (p : a*u=1) (q : b*v=1) (r : c*w=1) :
    area a u b v c w * (a*b*c) = (b-a)*(c-a)*(c-b) := by
  unfold area
  grind

theorem nonzeroArea (a u b v c w : K) (p : a*u=1) (q : b*v=1) (r : c*w=1)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    area a u b v c w ≠ 0 := by
  have e := areaIdentity a u b v c w p q r
  intro h
  have z : (b-a)*(c-a)*(c-b)=0 := by rw [← e,h]; grind
  grind

-- Four times the squared circumradius, with the area denominator cleared.
theorem formula (a u b v c w : K) (p : a*u=1) (q : b*v=1) (r : c*w=1) :
    dist2 a u b v * dist2 b v c w * dist2 c w a u =
    F (a^2) (b^2) (c^2) * area a u b v c w ^ 2 := by
  have n : a^2*b^2*c^2 ≠ 0 := by grind
  have h : F (a^2) (b^2) (c^2) * (a^2*b^2*c^2) =
      (1+a^2*b^2)*(1+b^2*c^2)*(1+c^2*a^2) := by unfold F; grind
  have eq : (dist2 a u b v * dist2 b v c w * dist2 c w a u) * (a^2*b^2*c^2)^2 =
      (F (a^2) (b^2) (c^2) * area a u b v c w ^ 2) * (a^2*b^2*c^2)^2 := by
    calc
      _ = (dist2 a u b v*(a*b)^2)*(dist2 b v c w*(b*c)^2)*
          (dist2 c w a u*(c*a)^2) := by grind
      _ = ((1+a^2*b^2)*(1+b^2*c^2)*(1+c^2*a^2))*
          ((b-a)*(c-a)*(c-b))^2 := by
        rw [chord a u b v p q, chord b v c w q r, chord c w a u r p]
        grind
      _ = _ := by rw [← h, ← areaIdentity a u b v c w p q r]; grind
  have cancel (x y z : K) (hn : z ≠ 0) (hh : x*z^2=y*z^2) : x=y := by grind
  exact cancel _ _ _ n eq

def quartic (l m n x : K) := x^4 + l*x^3 + m*x^2 + n*x + 1

theorem circle (a u l m n : K) (p : a*u=1)
    (h : a^2+u^2+l*a+m+n*u=0) : quartic l m n a = 0 := by
  unfold quartic
  have := congrArg (fun x : K => x*a^2) h
  grind

-- Synthetic division by three known roots.
theorem fourRoots (a b c d l m n : K)
    (ha : quartic l m n a=0) (hb : quartic l m n b=0)
    (hc : quartic l m n c=0) (hd : quartic l m n d=0)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) : a*b*c*d=1 := by
  let g := fun x => x^3+(l+a)*x^2+(m+a*(l+a))*x+n+a*(m+a*(l+a))
  let h := fun x => x^2+(l+a+b)*x+(m+a*(l+a))+b*(l+a+b)
  have f1 (x : K) : quartic l m n x - quartic l m n a = (x-a)*g x := by
    unfold quartic g; grind
  have f2 (x : K) : g x - g b = (x-b)*h x := by unfold g h; grind
  have f3 (x : K) : h x - h c = (x-c)*(x+c+l+a+b) := by unfold h; grind
  have r1 (x : K) (ne : a ≠ x) (e : quartic l m n x=0) : g x=0 := by
    have := f1 x; grind
  have gb := r1 b ab hb
  have gc := r1 c ac hc
  have gd := r1 d ad hd
  have hc' : h c=0 := by have := f2 c; grind
  have hd' : h d=0 := by have := f2 d; grind
  have last : d+c+l+a+b=0 := by have := f3 d; grind
  have z : quartic l m n 0=1 := by unfold quartic; grind
  have := f1 0
  have := f2 0
  have := f3 0
  grind

theorem productOne (a b c d x : K) (h : a*b*c*d=1) :
    quartic (-(a+b+c+d)) (a*b+a*c+a*d+b*c+b*d+c*d)
      (-(a*b*c+a*b*d+a*c*d+b*c*d)) x = (x-a)*(x-b)*(x-c)*(x-d) := by
  unfold quartic
  grind

theorem toCircle (a u l m n : K) (p : a*u=1) (h : quartic l m n a=0) :
    a^2+u^2+l*a+m+n*u=0 := by
  unfold quartic at h
  have := congrArg (fun x : K => x*u^2) h
  grind

theorem change (a b c d : K)
    (p : a ≠ 0) (q : b ≠ 0) (r : c ≠ 0) (s : d ≠ 0) :
    (F a b d - F a b c)*(a*b*c*d) =
      (1+a*b)*(d-c)*(a*b*c*d-1) := by
  have divMul (x y : K) (hy : y ≠ 0) : x / y * y = x := by grind
  have h (x : K) (hx : x ≠ 0) :
      F a b x * (a*b*x) = (1+a*b)*(1+b*x)*(1+x*a) := by
    exact divMul _ _ (by grind)
  calc
    _ = F a b d*(a*b*d)*c - F a b c*(a*b*c)*d := by grind
    _ = _ := by rw [h d s,h c r]; grind

theorem sharedFactor (a b c d : K)
    (p : a ≠ 0) (q : b ≠ 0) (r : c ≠ 0) (s : d ≠ 0)
    (u : 1+a*b ≠ 0) (v : d ≠ c) (equal : F a b d = F a b c) :
    a*b*c*d=1 := by
  have h := change a b c d p q r s
  rw [equal] at h
  have cancel (x y z : K) (nx : x ≠ 0) (ny : y ≠ 0) (e : x*y*(z-1)=0) :
      z=1 := by grind
  exact cancel (1+a*b) (d-c) _ u (by grind) (by rw [← h]; grind)

-- Real and imaginary parts after squaring a complex chart coordinate.
theorem squareParts (a u : K) (p : a*u=1) :
    (a^2-u^2)*a^2=(a^2)^2-1 ∧ a*u+u*a=2 := by grind

-- Nonvanishing determinant for two different squared labels with positive product.
theorem realPartsDistinct (x y u v : K)
    (hx : x*u=x^2-1) (hy : y*v=y^2-1) (ne : x ≠ y) (nz : x*y+1 ≠ 0) :
    u ≠ v := by
  intro h
  have eq : (x-y)*(x*y+1)=0 := by grind
  grind
end

abbrev I := Fin 5

-- A repetition is witnessed by two different triples, each of distinct indices.
def Repeats {K : Type} [Field K] (x : I → K) :=
  ∃ a b c d e f : I, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ d ≠ e ∧ d ≠ f ∧ e ≠ f ∧
    b ≠ d ∧ b ≠ e ∧ b ≠ f ∧ F (x a) (x b) (x c) = F (x d) (x e) (x f)

theorem spare : ∀ i j : I, i ≠ j → ∃ k l : I,
    k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ k ≠ l := by decide +kernel

theorem onto (g : I → I) (h : ∀ i j, g i = g j → i=j) (k : I) : ∃ i, g i = k := by
  apply Classical.byContradiction
  intro miss
  have ns : [k,g 0,g 1,g 2,g 3,g 4].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
    grind
  have hsub : [k,g 0,g 1,g 2,g 3,g 4] ⊆ List.finRange 5 := fun i _ => List.mem_finRange i
  have le := ns.length_le_of_subset hsub
  simp at le

-- Every five choices from five magnitudes give a repeat under one equation.
theorem cover {K : Type} [Field K] (x : I → K)
    (tie : F (x 0) (x 1) (x 2) = F (x 0) (x 3) (x 4)) (g : I → I) :
    Repeats (fun i => x (g i)) := by
  by_cases inj : ∀ i j, g i=g j → i=j
  · obtain ⟨a,ha⟩ := onto g inj 0
    obtain ⟨b,hb⟩ := onto g inj 1
    obtain ⟨c,hc⟩ := onto g inj 2
    obtain ⟨d,hd⟩ := onto g inj 3
    obtain ⟨e,he⟩ := onto g inj 4
    refine ⟨a,b,c,a,d,e,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> grind
  · obtain ⟨i,j,h,ne⟩ : ∃ i j, g i=g j ∧ i ≠ j := by grind
    obtain ⟨k,l,ki,kj,li,lj,kl⟩ := spare i j ne
    exact ⟨k,i,l,k,j,l,ki,kl,Ne.symm li,kj,kl,Ne.symm lj,Ne.symm ki,ne,Ne.symm li,
      by simp [h]⟩

-- Direct coordinate version. The value is 4R^2 from the area formula.
def fourR2 {K : Type} [Field K] (a b : I → K) (i j k : I) :=
  dist2 (a i) (b i) (a j) (b j) * dist2 (a j) (b j) (a k) (b k) *
  dist2 (a k) (b k) (a i) (b i) / area (a i) (b i) (a j) (b j) (a k) (b k)^2

theorem chartCover {K : Type} [Field K] (x : I → K)
    (tie : F (x 0) (x 1) (x 2) = F (x 0) (x 3) (x 4)) (g : I → I)
    (a b : I → K) (chart : ∀ i, a i*b i=1)
    (sq : ∀ i, (a i)^2=x (g i)) (inj : ∀ i j, i ≠ j → a i ≠ a j) :
    ∃ i j k l m n : I, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ l ≠ m ∧ l ≠ n ∧ m ≠ n ∧
      j ≠ l ∧ j ≠ m ∧ j ≠ n ∧ fourR2 a b i j k = fourR2 a b l m n := by
  have div (q y : K) (ny : y ≠ 0) : q*y^2/y^2=q := by grind
  have val (i j k : I) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
      fourR2 a b i j k = F (x (g i)) (x (g j)) (x (g k)) := by
    have areaNe := nonzeroArea _ _ _ _ _ _ (chart i) (chart j) (chart k)
      (inj i j ij) (inj i k ik) (inj j k jk)
    unfold fourR2
    rw [formula _ _ _ _ _ _ (chart i) (chart j) (chart k), div _ _ areaNe,
        sq i,sq j,sq k]
  obtain ⟨i,j,k,l,m,n,h1,h2,h3,h4,h5,h6,h7,h8,h9,e⟩ := cover x tie g
  exact ⟨i,j,k,l,m,n,h1,h2,h3,h4,h5,h6,h7,h8,h9,
    (val i j k h1 h2 h3).trans (e.trans (val l m n h4 h5 h6).symm)⟩

def sample : I → Rat := fun i => [2,8/5,3,10/9,4][i.val]!
theorem sampleOrder : 1 < sample 3 ∧ sample 3 < sample 1 ∧ sample 1 < sample 0 ∧
    sample 0 < sample 2 ∧ sample 2 < sample 4 := by decide +kernel
theorem exampleTie : F (sample 0) (sample 1) (sample 2) = 1421/80 ∧
    F (sample 0) (sample 3) (sample 4) = 1421/80 := by decide +kernel

theorem exampleCoverage (g : I → I) : Repeats (fun i => sample (g i)) :=
  cover sample (exampleTie.1.trans exampleTie.2.symm) g

theorem edgeCounts (a b c d : Nat) (ha : a=2 ∨ a=3) (hb : b=2 ∨ b=3)
    (hc : c=2 ∨ c=3) (hd : d=2 ∨ d=3) :
    3+2*(a+b+c+d) ∈ [19,21,23,25,27] := by
  simp only [List.mem_cons,List.not_mem_nil]
  omega

#print axioms formula
#print axioms fourRoots
#print axioms productOne
#print axioms toCircle
#print axioms change
#print axioms cover
#print axioms chartCover
#print axioms exampleCoverage
#print axioms edgeCounts
end
end TenSites
