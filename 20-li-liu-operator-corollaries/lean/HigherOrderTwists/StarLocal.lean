import HigherOrderTwists.Families
import HigherOrderTwists.WildFour

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherOrderTwists

namespace StarLocal
open WildFour

/-- After the new valuation has been removed, the four candidates
are 1,-1,2,-2. The two equations test the dyadic and fresh places. -/
def candidates (u : ℕ) : List ℕ :=
  ([0,3,4,7].filter fun j =>
    (mask 2 ((15-u)/2)).testBit j &&
      decide (j%4/3 = (if u%8=3 then j/4 else 0)))

theorem residual_odd : candidates 3 = [0,7] ∧ candidates 7 = [0] ∧
    candidates 11 = [0] ∧ candidates 15 = [0,4] := by decide +kernel

theorem no_even : ∀ i : Fin 8, ∀ j : Fin 4,
    (mask 0 i).testBit (4+j.val) = false := by decide +kernel

def positiveSide (p : ℕ) : Bool :=
  (mask 2 ((p^2%16)/2)).testBit 4 && decide (p%8=7)

theorem square_case : positiveSide 3 = false ∧ positiveSide 7 = true ∧
    positiveSide 11 = false ∧ positiveSide 15 = true ∧
    mask 0 3 = 15 ∧ mask 0 7 = 9 := by decide +kernel

/-- All auxiliary exponents coincide with the fresh exponent before normalization. -/
def oddSolutions (k u : ℕ) :=
  {x : (Fin k → Bool) × Bool × ℕ // (∀ i, x.1 i=x.2.1) ∧ x.2.2 ∈ candidates u}

def reduce (k u : ℕ) :
    oddSolutions k u ≃ Bool × {j : ℕ // j ∈ candidates u} where
  toFun x := (x.val.2.1,⟨x.val.2.2,x.property.2⟩)
  invFun x := ⟨(fun _ => x.1,x.1,x.2.val),fun _ => rfl,x.2.property⟩
  left_inv x := by
    apply Subtype.ext
    exact Prod.ext (funext fun i => (x.property.1 i).symm) rfl
  right_inv _ := rfl

theorem swapped : 3^3%16=11 ∧ 11^3%16=3 ∧ 7^3%16=7 := by decide

end StarLocal

end HigherOrderTwists
