import Init
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

namespace PackedIntervals
def homogenize (x y : Int) : List Int → Int
  | [] => 0
  | a::p => a*y^p.length + x*homogenize x y p

def radix : Nat := 2^2688
def flags (k : Nat) : Nat := (radix^k-1)/(radix-1)*(radix/2)

def check (p : List Int) (a b c d : Nat) : Bool :=
  let f := flags p.length
  let u := homogenize (Int.ofNat (a+b*radix)) (Int.ofNat (c+d*radix)) p
  let bound := homogenize (Int.ofNat (a+b)) (Int.ofNat (c+d)) (p.map (fun v => .ofNat v.natAbs))
  bound.toNat < radix/2 && ((u + Int.ofNat f).toNat &&& f) == f

def pieces (p : List Int) (den r : Nat) : Nat → List Nat → Bool
  | a, [] => a == r
  | a, b::t => a < b && check p a b den den && pieces p den r b t

def band (p : List Int) (l h scale : Nat) (cuts : List Nat) : Bool :=
  if h = 0 then l == 8500 && check p 85 1 1 0
  else 0 < scale && l < h && pieces p (100*scale) (h*scale) (l*scale) cuts

theorem split (p : List Int) (den r a b : Nat) (t : List Nat)
    (h : pieces p den r a (b::t) = true) :
    a < b ∧ check p a b den den = true ∧ pieces p den r b t = true := by
  simp only [pieces,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

end PackedIntervals

#print axioms PackedIntervals.split
