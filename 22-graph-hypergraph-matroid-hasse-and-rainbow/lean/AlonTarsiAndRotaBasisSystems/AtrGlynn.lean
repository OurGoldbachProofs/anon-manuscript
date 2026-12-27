import AlonTarsiAndRotaBasisSystems.AtrGlynnSieve
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Averaging linear maps over a finite field

A singular endomorphism has kernel translates of equal weight. Summing
over the coordinate of a nonzero kernel vector kills all of them.
In the invertible case we simply change variables. Applying this to
each Boolean matrix gives Glynn's congruence and its extension-field limit.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Atr.Glynn

noncomputable section

variable {n : ℕ} {K : Type*} [Field K] [Fintype K]

/-- The fiber sums in a nontrivial kernel direction all coincide. -/
theorem singular_sum (M : Matrix (Fin n) (Fin n) K) (h : M.det = 0)
    (F : (Fin n → K) → K) : ∑ y, F (M.mulVec y) = 0 := by
  classical
  obtain ⟨v, hv, hk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  obtain ⟨i, hi⟩ := not_forall.mp (mt funext hv)
  change v i ≠ 0 at hi
  let g (a : K) := ∑ y : { y : Fin n → K // y i = a }, F (M.mulVec y)
  have he (a : K) : g 0 = g a := by
    let w := (a / v i) • v
    have hw : w i = a := div_mul_cancel₀ a hi
    let e := Equiv.subtypeEquiv (Equiv.addRight w)
      (p := fun y => y i = 0) (q := fun y => y i = a) (by
        intro y
        change y i = 0 ↔ y i + w i = a
        rw [hw, add_eq_right])
    refine Fintype.sum_equiv e _ _ fun y => ?_
    change F (M.mulVec y) = F (M.mulVec (y.val + (a / v i) • v))
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hk, smul_zero, add_zero]
  rw [← Fintype.sum_fiberwise (fun y : Fin n → K => y i)]
  change ∑ a, g a = 0
  rw [Finset.sum_congr rfl (g := fun _ => g 0) (fun a _ => (he a).symm)]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, FiniteField.cast_card_eq_zero, zero_mul]

/-- Pullback of any field-valued observable through a square linear map. -/
theorem pullback (M : Matrix (Fin n) (Fin n) K) (F : (Fin n → K) → K) :
    (∑ y, F (M.mulVec y)) = M.det ^ (Fintype.card K - 1) * ∑ y, F y := by
  by_cases h : M.det = 0
  · have hp : 0 < Fintype.card K - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
    rw [singular_sum M h F, h, zero_pow hp.ne', zero_mul]
  · rw [FiniteField.pow_card_sub_one_eq_one _ h, one_mul]
    exact Fintype.sum_bijective M.mulVec
      (Finite.injective_iff_bijective.mp (Matrix.mulVec_injective_of_det_ne_zero h))
      _ _ (fun _ => rfl)

/-- The top power has total weight −1. -/
theorem top_sum (K : Type*) [Field K] [Fintype K] :
    (∑ x : K, x ^ (Fintype.card K - 1)) = -1 := by
  classical
  have hp : 0 < Fintype.card K - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have h (x : K) : x ^ (Fintype.card K - 1) = 1 - (if 0 = x then 1 else 0) := by
    by_cases hx : x = 0
    · rw [hx, zero_pow hp.ne', ite_eq_left rfl, sub_self]
    · rw [FiniteField.pow_card_sub_one_eq_one _ hx, ite_eq_right (Ne.symm hx), sub_zero]
  simp_rw [h]
  rw [Finset.sum_sub_distrib, Fintype.sum_ite_eq, Finset.sum_const, Finset.card_univ,
    nsmul_one, FiniteField.cast_card_eq_zero, zero_sub]

/-- Factor the sum by coordinates. -/
theorem vector_sum (h : n + 1 = Fintype.card K) :
    (∑ y : Fin n → K, ∏ i, y i ^ n) = (-1 : K) ^ n := by
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => K) (fun _ x => x ^ n)]
  have he : (∑ x : K, x ^ n) = -1 := by
    simpa only [← h, Nat.add_sub_cancel] using top_sum K
  simp_rw [he]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- First perform the sum over all Boolean matrices, with the argument fixed. -/
theorem average_board {R : Type*} [CommRing R] (y : Fin n → R) :
    (∑ b : Fin n → Fin n → Bool, (∏ i, weight R (b i)) *
      ∏ i, ((board R b).mulVec y i) ^ n) =
      (n.factorial : R) ^ n * ∏ i, y i ^ n := by
  simp_rw [← Finset.prod_mul_distrib]
  change (∑ b : Fin n → Fin n → Bool,
    ∏ i, weight R (b i) * (∑ j, bit R (b i j) * y j) ^ n) = _
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Fin n → Bool)
    (fun _ s => weight R s * (∑ j, bit R (s j) * y j) ^ n)]
  simp_rw [mask_power]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, Finset.prod_pow]

/-- The signed coefficient at one less than any finite field order. -/
theorem factorial_identity (h : n + 1 = Fintype.card K) :
    (coefficient n : K) = (n.factorial : K) ^ n := by
  have he : Fintype.card K - 1 = n := by rw [← h, Nat.add_sub_cancel]
  have hb (b : Fin n → Fin n → Bool) :
      (board K b).det ^ n * (-1 : K) ^ n =
        ∑ y, ∏ i, ((board K b).mulVec y i) ^ n := by
    have H := pullback (board K b) (fun y => ∏ i, y i ^ n)
    rw [he, vector_sum h] at H
    exact H.symm
  apply mul_right_cancel₀ (pow_ne_zero n (neg_ne_zero.mpr (one_ne_zero (α := K))))
  rw [← mask_det, Finset.sum_mul]
  simp_rw [mul_assoc, hb, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [average_board]
  rw [← Finset.mul_sum, vector_sum h]

/-- Glynn's prime case, with no parity hypothesis needed for the congruence. -/
theorem prime_residue {p : ℕ} [hp : Fact (Nat.Prime p)] (h : n + 1 = p) :
    (coefficient n : ZMod p) = 1 := by
  have hn : n < p := h ▸ Nat.lt_succ_self n
  have hf : (n.factorial : ZMod p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p, hp.out.dvd_factorial]
    exact Nat.not_le.mpr hn
  have hc : n + 1 = Fintype.card (ZMod p) := h.trans (ZMod.card p).symm
  rw [factorial_identity hc]
  simpa only [← hc, Nat.add_sub_cancel] using FiniteField.pow_card_sub_one_eq_one _ hf

theorem prime_nonzero {p : ℕ} (hp : Nat.Prime p) (h : n + 1 = p) :
    coefficient n ≠ 0 := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  intro hz
  have hr := prime_residue h
  rw [hz, Int.cast_zero] at hr
  exact zero_ne_one hr

/-- In a proper extension the same extraction returns zero. -/
theorem extension_zero {p : ℕ} [CharP K p] (hp : Nat.Prime p)
    (h : n + 1 = Fintype.card K) (he : p < Fintype.card K) :
    (coefficient n : K) = 0 := by
  have hpn : p ≤ n := Nat.lt_succ_iff.mp (he.trans_eq h.symm)
  have hf : (n.factorial : K) = 0 :=
    (CharP.cast_eq_zero_iff K p _).mpr (hp.dvd_factorial.mpr hpn)
  rw [factorial_identity h, hf, zero_pow (hp.pos.trans_le hpn).ne']

end

end Atr.Glynn
