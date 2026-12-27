import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExplicitLValuesAndPrimeBiases.ResidueEnvelope

theorem logarithmicTangent (x a : ℝ) (hx : 0 < x) (ha : 0 < a) :
    Real.log x - Real.log a ≤ (x - a) / a := by
  rw [← Real.log_div hx.ne' ha.ne', sub_div, div_self ha.ne']
  exact Real.log_le_sub_one_of_pos (div_pos hx ha)

theorem twiceTangent (x a k : ℝ) (hx : 0 < x) (ha : 0 < a)
    (hu : 0 < k + 2 * Real.log x) (hv : 0 < k + 2 * Real.log a) :
    Real.log (k + 2 * Real.log x) - Real.log (k + 2 * Real.log a) ≤
      (2 / (a * (k + 2 * Real.log a))) * (x - a) := by
  apply (logarithmicTangent _ _ hu hv).trans
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hv (mul_pos ha hv)]
  have ht := (le_div_iff₀ ha).mp (logarithmicTangent x a hx ha)
  have h := mul_le_mul_of_nonneg_right ht hv.le
  linarith only [h]

theorem tangentSum {ι : Type} (s : Finset ι) (w x : ι → ℝ) (a c : ℝ)
    (mean : ∑ i ∈ s, w i * x i = (∑ i ∈ s, w i) * a) :
    ∑ i ∈ s, w i * (c * (x i - a)) = 0 := by
  calc
    _ = c * ((∑ i ∈ s, w i * x i) - (∑ i ∈ s, w i) * a) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := by rw [mean, sub_self, mul_zero]

theorem jensenResidue {ι : Type} (s : Finset ι) (w x : ι → ℝ) (k a : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 0 < x i)
    (hu : ∀ i ∈ s, 0 < k + 2 * Real.log (x i))
    (ha : 0 < a) (hv : 0 < k + 2 * Real.log a)
    (mean : ∑ i ∈ s, w i * x i = (∑ i ∈ s, w i) * a) :
    (∑ i ∈ s, w i * Real.log (k + 2 * Real.log (x i))) ≤
      (∑ i ∈ s, w i) * Real.log (k + 2 * Real.log a) := by
  apply sub_nonpos.mp
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  rw [← tangentSum s w x a (2 / (a * (k + 2 * Real.log a))) mean]
  apply Finset.sum_le_sum
  intro i hi
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (twiceTangent _ _ _ (hx i hi) ha (hu i hi) hv) (hw i hi)

theorem conductorMean {ι : Type} (s : Finset ι) (d q : ι → ℝ)
    (hd : ∀ i ∈ s, 0 < d i) (D g b : ℝ) (hg : 1 < g)
    (hdim : ∑ i ∈ s, d i ^ 2 = g - 1) (hcond : ∑ i ∈ s, d i * q i = D) :
    ∑ i ∈ s, d i ^ 2 * (b + q i / d i) =
      (∑ i ∈ s, d i ^ 2) * (b + D / (g - 1)) := by
  have hn : 0 < g - 1 := by linarith
  calc
    _ = (∑ i ∈ s, d i ^ 2) * b + (∑ i ∈ s, d i * q i) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have h := hd i hi
      field_simp
    _ = _ := by rw [hdim, hcond]; field_simp

theorem degreeExponent {ι : Type} (s : Finset ι) (d : ι → ℕ)
    (b : ℝ) : (∏ i ∈ s, (b ^ d i) ^ d i) = b ^ (∑ i ∈ s, d i ^ 2) := by
  simp only [← pow_mul, sq, Finset.prod_pow_eq_pow_sum]

theorem residueProduct {ι : Type} (s : Finset ι) (d : ι → ℕ)
    (L B : ι → ℝ) (h : ∀ i ∈ s, 0 < L i)
    (edge : ∀ i ∈ s, L i ≤ B i ^ d i) :
    Real.log (∏ i ∈ s, L i ^ d i) ≤ ∑ i ∈ s, (d i : ℝ) ^ 2 * Real.log (B i) := by
  rw [Real.log_prod (fun i hi => pow_ne_zero _ (h i hi).ne')]
  apply Finset.sum_le_sum
  intro i hi
  have he := Real.log_le_log (h i hi) (edge i hi)
  rw [Real.log_pow] at he ⊢
  rw [sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)

theorem edgeCut (value short d logP Z X scale : ℝ) (hs : 0 < scale) (hx : 0 < X)
    (he : |value - short| ≤ (2 * Z / X + 4 * d / X ^ 2) / scale)
    (hp : |short| ≤ d * logP) (hZ : Z ≤ d * X) :
    |value| ≤ d * (logP + (2 + 4 / X ^ 2) / scale) := by
  have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hZ (by norm_num : (0:ℝ) ≤ 2)) hx.le
  have hk : 2 * (d * X) / X = 2 * d := by field_simp
  rw [hk] at hh
  have h := div_le_div_of_nonneg_right (add_le_add_left hh (4 * d / X ^ 2)) hs.le
  have ht := abs_sub_le value short 0
  rw [sub_zero, sub_zero] at ht
  apply (ht.trans (add_le_add (he.trans h) hp)).trans
  exact le_of_eq (by ring)

theorem classFormula (a k lo hi factor : ℝ)
    (hf : 0 < factor) (hk : k = factor * a) (h₁ : lo ≤ k) (h₂ : k ≤ hi) :
    lo / factor ≤ a ∧ a ≤ hi / factor := by
  rw [div_le_iff₀ hf, le_div_iff₀ hf, mul_comm a factor, ← hk]
  exact ⟨h₁,h₂⟩

end ExplicitLValuesAndPrimeBiases.ResidueEnvelope
