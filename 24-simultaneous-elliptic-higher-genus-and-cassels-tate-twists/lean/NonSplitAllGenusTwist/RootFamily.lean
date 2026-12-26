import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! A CRT construction. The template at every small prime and at an extra
marked prime can be specified independently of the order of the real roots. -/
namespace NonSplitAllGenusTwist.Roots
open Finset

theorem largeCRT (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (d a : ℕ → ℕ) (B : ℕ) :
    ∃ x : ℕ, B < x ∧ ∀ p ∈ S, x ≡ a p [MOD p ^ d p] := by
  let f (p : ℕ) := p ^ d p
  have pos : ∀ p ∈ S, f p ≠ 0 := fun p hp => pow_ne_zero _ (hS p hp).ne_zero
  have cp : (S : Set ℕ).Pairwise (Function.onFun Nat.Coprime f) := by
    intro p hp q hq hn
    exact Nat.coprime_pow_primes _ _ (hS p hp) (hS q hq) hn
  obtain ⟨t,ht⟩ := Nat.chineseRemainderOfFinset a f S pos cp
  let M := ∏ p ∈ S, f p
  have hm : M ≠ 0 := prod_ne_zero_iff.mpr pos
  refine ⟨t + M*(B+1), ?_, fun p hp => ?_⟩
  · have hb := Nat.mul_le_mul_right (B+1) (show 1 ≤ M by omega)
    omega
  have hd : f p ∣ M := dvd_prod_of_mem f hp
  have e := (Nat.modEq_zero_iff_dvd.mpr (hd.trans (dvd_mul_right M (B+1)))).add_left t
  rw [add_zero] at e
  exact e.trans (ht p hp)

end NonSplitAllGenusTwist.Roots
