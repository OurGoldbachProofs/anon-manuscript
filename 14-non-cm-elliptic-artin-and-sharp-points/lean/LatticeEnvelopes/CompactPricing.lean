import BlockPricing
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace CompactPricing
open BlockPricing

-- Scale the odd Laguerre coefficients by a common positive denominator.
def weight (d i : Nat) : Int :=
  ((List.range i).map fun j => (d + 2*j : Nat)).prod

def denom (i : Nat) : Int :=
  ((List.range i).map fun j => (2*(j+1) : Nat)).prod

def bill (d : Nat) : Nat → List Int → Int
  | _, [] => 0
  | i, w::ws => (if i%2 == 1 then 2 * w * weight d i * (denom 32 / denom i) else 0) +
    bill d (i+1) ws

def price (d : Nat) (w : List Int) (a n b : Int) (m : List Block) : Int :=
  (2*a+n*b-72*(m.map cost).sum) * denom 32 - bill d 0 w

def valid (d : Nat) (w : List Int) (a n b : Int) (m : List Block) : Bool :=
  w.length ≤ 32 && m.all positive && 0 < price d w a n b m

theorem extract (d : Nat) (w : List Int) (a n b : Int) (m : List Block)
    (h : valid d w a n b m = true) :
    m.all positive = true ∧ 0 < price d w a n b m := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.2,h.2⟩
end CompactPricing
#print axioms CompactPricing.extract
