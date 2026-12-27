import LogRankSignedRectangleAndTensorSystems.LrsBase
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {I J : Type} [Fintype I] [Fintype J]

-- Finite laws. A zero atom has weight zero. Absolute continuity is explicit
-- whenever the logarithm is used on a positive atom.
noncomputable def finiteKL (p q : I → ℝ) : ℝ :=
  ∑ i, p i * (Real.log (p i) - Real.log (q i))

theorem klAtom {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hac : 0 < p → 0 < q) :
    p - q ≤ p * (Real.log p - Real.log q) := by
  rcases hp.eq_or_lt with hz | h
  · rw [← hz, zero_mul]
    exact sub_nonpos.mpr hq
  have ht := Real.log_le_sub_one_of_pos (div_pos (hac h) h)
  rw [Real.log_div (hac h).ne' h.ne'] at ht
  have hm := mul_le_mul_of_nonneg_left ht h.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ h.ne', mul_one] at hm
  linarith only [hm]

theorem finiteKL_nonneg {p q : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hac : ∀ i, 0 < p i → 0 < q i) (h₁ : ∑ i, p i = 1) (h₂ : ∑ i, q i = 1) :
    0 ≤ finiteKL p q := by
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => klAtom (hp i) (hq i) (hac i)
  rw [Finset.sum_sub_distrib, h₁, h₂, sub_self] at ht
  exact ht

theorem finiteKL_density {p q : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i = 1)
    {D : ℝ} (hd : 0 < D) (hc : ∀ i, p i ≤ D * q i) :
    finiteKL p q ≤ Real.log D := by
  calc
    _ ≤ ∑ i, p i * Real.log D := by
      refine Finset.sum_le_sum fun i _ => ?_
      rcases (hp i).eq_or_lt with hz | h
      · rw [← hz, zero_mul, zero_mul]
      have hq : 0 < q i := pos_of_mul_pos_right (lt_of_lt_of_le h (hc i)) hd.le
      apply mul_le_mul_of_nonneg_left _ h.le
      have hl := Real.log_le_log h (hc i)
      rw [Real.log_mul hd.ne' hq.ne'] at hl
      linarith only [hl]
    _ = _ := by rw [← Finset.sum_mul, hm, one_mul]

noncomputable def finiteMI (w : Matrix I J ℝ) (p : I → ℝ) (q : J → ℝ) : ℝ :=
  ∑ i, ∑ j, w i j * (Real.log (w i j) - Real.log (p i) - Real.log (q j))

theorem productDivergence (w : Matrix I J ℝ) (p a : I → ℝ) (q b : J → ℝ)
    (hr : ∀ i, ∑ j, w i j = p i) (hc : ∀ j, ∑ i, w i j = q j)
    (ha : ∀ i j, w i j ≠ 0 → 0 < a i ∧ 0 < b j) :
    finiteKL (fun t : I × J => w t.1 t.2) (fun t => a t.1 * b t.2) =
      finiteMI w p q + finiteKL p a + finiteKL q b := by
  have hp : finiteKL p a = ∑ i, ∑ j, w i j * (Real.log (p i) - Real.log (a i)) := by
    unfold finiteKL
    simp_rw [← Finset.sum_mul, hr]
  have hq : finiteKL q b = ∑ i, ∑ j, w i j * (Real.log (q j) - Real.log (b j)) := by
    rw [Finset.sum_comm]
    unfold finiteKL
    simp_rw [← Finset.sum_mul, hc]
  rw [hp, hq]
  unfold finiteKL finiteMI
  rw [Fintype.sum_prod_type]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases e : w i j = 0
  · simp only [e, zero_mul, add_zero]
  rw [Real.log_mul (ha i j e).1.ne' (ha i j e).2.ne']
  ring

theorem productInformationBound (w : Matrix I J ℝ) (p a : I → ℝ) (q b : J → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hr : ∀ i, ∑ j, w i j = p i)
    (hc : ∀ j, ∑ i, w i j = q j) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (h₁ : ∑ i, p i = 1) (h₂ : ∑ i, a i = 1) (h₃ : ∑ j, b j = 1)
    {D : ℝ} (hd : 0 < D) (h : ∀ i j, w i j ≤ D * (a i * b j)) :
    finiteMI w p q ≤ Real.log D := by
  have hp : ∀ i, 0 ≤ p i := fun i => by
    rw [← hr]
    exact Finset.sum_nonneg fun j _ => hw i j
  have hq : ∀ j, 0 ≤ q j := fun j => by
    rw [← hc]
    exact Finset.sum_nonneg fun i _ => hw i j
  have he : ∑ j, q j = 1 := by
    simp_rw [← hc]
    rw [Finset.sum_comm]
    simp_rw [hr]
    exact h₁
  have hm : ∑ t : I × J, w t.1 t.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [hr]
    exact h₁
  have hv := finiteKL_density (p := fun t : I × J => w t.1 t.2)
    (q := fun t => a t.1 * b t.2) (fun t => hw t.1 t.2) hm hd (fun t => h t.1 t.2)
  have hac : ∀ i j, w i j ≠ 0 → 0 < a i ∧ 0 < b j := by
    intro i j hn
    have hpos := lt_of_lt_of_le (lt_of_le_of_ne (hw i j) (Ne.symm hn)) (h i j)
    have had := pos_of_mul_pos_right hpos hd.le
    exact ⟨pos_of_mul_pos_left had (hb j), pos_of_mul_pos_right had (ha i)⟩
  rw [productDivergence w p a q b hr hc hac] at hv
  have hpa : 0 ≤ finiteKL p a := by
    refine finiteKL_nonneg hp ha ?_ h₁ h₂
    intro i hi
    by_contra hn
    have hzero : ∀ j, w i j = 0 := fun j => by
      by_contra hh
      exact hn (hac i j hh).1
    rw [← hr] at hi
    simp [hzero] at hi
  have hqb : 0 ≤ finiteKL q b := by
    refine finiteKL_nonneg hq hb ?_ he h₃
    intro j hj
    by_contra hn
    have hzero : ∀ i, w i j = 0 := fun i => by
      by_contra hh
      exact hn (hac i j hh).2
    rw [← hc] at hj
    simp [hzero] at hj
  exact (le_add_of_nonneg_right hpa).trans ((le_add_of_nonneg_right hqb).trans hv)

end LogRankSignedRectangleAndTensorSystems
