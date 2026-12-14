import Std

/-! Exact finite coordinate certificate for a Steiner quadruple system.
Triangle radii are compared after clearing the common factor 4. -/
namespace FanSteiner

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def sites : List (Int × Int) :=
  [(-8,1),(7,6),(8,3),(-5,-2),(8,-1),(-7,-6),(-8,-3),(5,2)]

abbrev Point := Int × Int
def sub (a b : Point) : Point := (a.1-b.1,a.2-b.2)
def det (a b : Point) := a.1*b.2-a.2*b.1
def area (a b c : Point) := det (sub b a) (sub c a)
def dist2 (a b : Point) :=
  let v := sub a b
  v.1*v.1+v.2*v.2

def incircle (a b c d : Point) :=
  dist2 a b * area a c d - dist2 a c * area a b d + dist2 a d * area a b c

def choose {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, x::xs => (choose k xs).map (x :: ·) ++ choose (k+1) xs

def general : Bool :=
  sites.length == 8 && decide sites.Nodup &&
  (choose 3 sites).all (fun
    | [a,b,c] => area a b c != 0
    | _ => false) &&
  (choose 4 sites).all (fun
    | [a,b,c,d] => incircle a b c d != 0
    | _ => false)

abbrev Group := List Nat
def ids := List.range 8
def inside (s t : Group) := s.all (fun i => t.contains i)
def isBlock (s : Group) := s.foldl Nat.xor 0 == 0
def blocks := (choose 4 ids).filter isBlock
def blockCount (s : Group) := (blocks.filter (inside s)).length
def steiner : Bool :=
  blocks.length == 14 && (choose 3 ids).all (fun t => blockCount t == 1) &&
  (choose 5 ids).all (fun s => (blocks.filter (fun t => inside t s)).length == 1)

def ratio : List Point → Int × Int
  | [a,b,c] => (dist2 a b * dist2 b c * dist2 c a, area a b c * area a b c)
  | _ => (0,0)

def same (r s : Int × Int) := r.1*s.2 == s.1*r.2

def repeats (s : Group) : Nat :=
  let rs := (choose 3 (s.map (fun i => sites[i]!))).map ratio
  ((choose 2 rs).filter (fun
    | [a,b] => same a b
    | _ => false)).length

def doubleBlock (s : Group) :=
  s.all (fun i => s.contains (Nat.xor i 4))

def exactBlocks : Bool :=
  (choose 4 ids).all (fun s =>
    repeats s == if isBlock s then (if doubleBlock s then 2 else 1) else 0)

def fiveTest : Bool :=
  (choose 5 ids).all (fun s =>
    repeats s == if blocks.any (fun t => inside t s && doubleBlock t) then 2 else 1)

theorem generalPosition : general = true := by decide +kernel
theorem design : steiner = true := by decide +kernel
theorem multiplicities : exactBlocks = true ∧
    (blocks.filter doubleBlock).length = 6 := by decide +kernel
theorem fiveCoverage : fiveTest = true := by decide +kernel
#print axioms generalPosition
#print axioms design
#print axioms multiplicities
#print axioms fiveCoverage
end FanSteiner

namespace FanSteiner

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-- Count shared-side pairs on all 2+2 supports for the split with left side s. -/
def mixedCount (s : Group) : Nat :=
  (((choose 4 ids).filter (fun t => (t.filter (fun i => s.contains i)).length == 2)).map
    repeats).sum

def splitCounts := blocks.map mixedCount

theorem mixedMultiplicities :
    splitCounts.count 16 = 6 ∧ splitCounts.count 18 = 8 ∧
    splitCounts.length = 14 := by decide +kernel

#print axioms mixedMultiplicities
end FanSteiner
