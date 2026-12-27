import ListEdgeColoringPfaffianAndBurnsideSystems.LecGlynnGeneric
import Mathlib.NumberTheory.Wilson

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Glynn

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

/-- The generic coefficient is a product of multinomials, one from each row. -/
theorem det_coeff (A : I → I → ℕ) (hr : ∀ i, ∑ j, A i j = p - 1)
    (hc : ∀ j, ∑ i, A i j = p - 1) :
    ((generic I (ZMod p)).det ^ (p - 1)).coeff (profile A) =
      ∏ i, (Nat.multinomial Finset.univ (A i) : ZMod p) := by
  rw [← formula]
  exact generic_coeff A hr hc

/-- Glynn's factorial-weighted congruence, with arbitrary matrix dimension. -/
theorem glynn (A : I → I → ℕ) (hr : ∀ i, ∑ j, A i j = p - 1)
    (hc : ∀ j, ∑ i, A i j = p - 1) :
    (∏ i, ∏ j, ((A i j).factorial : ZMod p)) *
      ((generic I (ZMod p)).det ^ (p - 1)).coeff (profile A) =
      (-1 : ZMod p) ^ Fintype.card I := by
  rw [det_coeff A hr hc, ← Finset.prod_mul_distrib]
  calc
    _ = ∏ _ : I, (-1 : ZMod p) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Nat.cast_prod, ← Nat.cast_mul, Nat.multinomial_spec, hr, ZMod.wilsons_lemma]
    _ = _ := by simp

end Lec.Glynn
