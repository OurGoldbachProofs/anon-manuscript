import HigherOrderTwists.Descent
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherOrderTwists

namespace Families

/-- The only old exponents allowed by the star of nonsquare symbols. -/
def Star (k : ℕ) := {x : (Fin k → Bool) × Bool // ∀ i, x.1 i=x.2}

def readStar (k : ℕ) : Star k ≃ Bool where
  toFun x := x.val.2
  invFun b := ⟨(fun _ => b,b),fun _ => rfl⟩
  left_inv x := by
    apply Subtype.ext
    exact Prod.ext (funext fun i => (x.property i).symm) rfl
  right_inv _ := rfl

def starUnits (k : ℕ) (u : Type) :
    Star k × u ≃ Bool × u := Equiv.prodCongr (readStar k) (Equiv.refl _)

instance (k : ℕ) : Fintype (Star k) := Fintype.ofEquiv _ (readStar k).symm

theorem star_card (k : ℕ) (u : Type) [Fintype u] :
    Fintype.card (Star k × u) = 2 * Fintype.card u := by
  rw [Fintype.card_congr (starUnits k u)]
  simp

theorem quartic_pair (k : ℕ) :
    Fintype.card (Star k × Unit) = 2 ∧ Fintype.card (Star k × Bool) = 4 := by
  simp only [star_card]; decide

theorem quartic_wall (k c d : ℕ) (ratio : d+2+k ≤ c) 
    (h : 2 ≤ k) : 4 ≤ c := by omega

theorem square_support (xs : List ℕ) (good : ∀ q ∈ xs, q%9=1) :
    xs.prod%9=1 := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    rw [List.prod_cons,Nat.mul_mod,good q (by simp),ih (fun z hz => good z (by simp [hz]))]

theorem cubic_pair (xs : List ℕ) (good : ∀ q ∈ xs, q%9=1) :
    2*xs.prod^2*13^2%9=5 ∧ 2*xs.prod^2*37^2%9=2 := by
  have h := square_support xs good
  rw [Nat.mul_mod (2*_) (13^2),Nat.mul_mod (2*_) (37^2),
    Nat.mul_mod 2 (xs.prod^2),Nat.pow_mod,h]
  decide

theorem cubic_rank (c d r loc : ℕ) (line : d+loc=1)
    (index : c+r=d) (wild : loc+r=1) : c=0 ∧ d=r := by omega

theorem sextic_wall {c d k : ℕ} (many : 4 ≤ k) (cost : d+k ≤ c+2) :
    2 ≤ c := by omega

end Families

end HigherOrderTwists
