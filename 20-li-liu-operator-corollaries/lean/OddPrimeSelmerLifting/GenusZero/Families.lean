import OddPrimeSelmerLifting.GenusZero.TwoDescent
import OddPrimeSelmerLifting.Family

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddPrimeSelmerLifting.GenusZero

open Finset

/-- For any number of inert auxiliary primes, the single-place
zero-width transfer iterates without accumulating a loss. -/
theorem preserve (f : Finset ℕ → ℕ) (S : Finset ℕ)
    (step : ∀ T ⊆ S, ∀ q ∈ S, q ∉ T → CommonStrict (f T) (f (insert q T)) 0) :
    f S = f ∅ := by
  induction S using Finset.induction_on with
  | empty => rfl
  | @insert q T h ih =>
    have sub := subset_insert q T
    rw [← inert_transfer (step T sub q (mem_insert_self _ _) h)]
    exact ih (fun A hA p hp => step A (hA.trans sub) p (mem_insert_of_mem hp))

theorem inert_classes {q : ℕ} (h : q ≡ 25 [MOD 72]) :
    q % 8 = 1 ∧ q % 3 = 1 ∧ q % 9 = 7 := by
  unfold Nat.ModEq at h
  omega

theorem old_units (S : Finset ℕ) (h : ∀ q ∈ S, q ≡ 25 [MOD 72]) :
    (∏ q ∈ S, q) ≡ 1 [MOD 24] := by
  refine prod_induction (fun q : ℕ => q) (fun n => n ≡ 1 [MOD 24]) ?_ rfl ?_
  · intro a b ha hb
    exact ha.mul hb
  · intro q hq
    have := h q hq
    unfold Nat.ModEq at *
    omega

theorem collision_family (S : Finset ℕ) (h : ∀ q ∈ S, q ≡ 25 [MOD 72])
    {p : ℕ} (hp : p ≡ 29 [MOD 72] ∨ p ≡ 11 [MOD 72]) :
    ((∏ q ∈ S, q)*p)%3 = 2 ∧
    (((∏ q ∈ S, q)*p)%8 = 5 ∨ ((∏ q ∈ S, q)*p)%8 = 3) ∧
    (p%9 = 2) := by
  have e := (old_units S h).mul_right p
  rw [one_mul] at e
  unfold Nat.ModEq at *
  omega

end OddPrimeSelmerLifting.GenusZero
