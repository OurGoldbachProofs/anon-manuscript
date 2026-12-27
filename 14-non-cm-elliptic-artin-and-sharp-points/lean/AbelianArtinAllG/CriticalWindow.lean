import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace AbelianArtinAllG.CriticalWindow

/-- The input is a finite logarithmic window. The scale s is positive. -/
theorem interpolate {ι : Type} (U : Finset ι) (w s : ι → ℝ)
    (hw : ∀ i ∈ U, 0 ≤ w i) (hs : ∀ i ∈ U, 0 < s i)
    {p q k t : ℝ} (hpq : Real.HolderConjugate p q) (cancel : k*q = t*p) :
    ∑ i ∈ U, w i ≤ (∑ i ∈ U, w i*s i^(-k))^(1/p) *
      (∑ i ∈ U, w i*s i^t)^(1/q) := by
  let f := fun i => (w i*s i^(-k))^(1/p)
  let g := fun i => (w i*s i^t)^(1/q)
  have hp := hpq.pos
  have hq := hpq.symm.pos
  have hi : 1/p + 1/q = 1 := by simpa only [one_div] using hpq.inv_add_inv_eq_one
  have hz : -k*(1/p)+t*(1/q) = 0 := by
    field_simp
    linarith
  have pair (i : ι) (h : i ∈ U) : w i = f i*g i := by
    dsimp [f,g]
    have hw' := hw i h
    have hs' := hs i h
    by_cases he : w i = 0
    · simp only [he, zero_mul, Real.zero_rpow (by positivity : (1:ℝ)/p ≠ 0)]
    rw [Real.mul_rpow hw' (by positivity), Real.mul_rpow hw' (by positivity),
        ← Real.rpow_mul hs'.le, ← Real.rpow_mul hs'.le,
        mul_mul_mul_comm, ← Real.rpow_add (lt_of_le_of_ne hw' (Ne.symm he)),
        ← Real.rpow_add hs', hi, hz, Real.rpow_one, Real.rpow_zero, mul_one]
  have factor (z b : ℝ) (hz' : 0 ≤ z) (hb : 0 < b) : (z^(1/b))^b = z := by
    rw [← Real.rpow_mul hz', one_div, inv_mul_cancel₀ hb.ne', Real.rpow_one]
  rw [Finset.sum_congr rfl pair]
  have hf (i : ι) (hi' : i ∈ U) : 0 ≤ f i := by
    have := hw i hi'
    have := hs i hi'
    dsimp [f]
    positivity
  have hg (i : ι) (hi' : i ∈ U) : 0 ≤ g i := by
    have := hw i hi'
    have := hs i hi'
    dsimp [g]
    positivity
  refine le_trans (Real.inner_le_Lp_mul_Lq_of_nonneg U hpq hf hg) (le_of_eq ?_)
  have h1 : (∑ i ∈ U, f i ^ p) = ∑ i ∈ U, w i*s i^(-k) := by
    apply Finset.sum_congr rfl
    intro i h
    exact factor _ _ (mul_nonneg (hw i h) (Real.rpow_nonneg (hs i h).le _)) hp
  have h2 : (∑ i ∈ U, g i ^ q) = ∑ i ∈ U, w i*s i^t := by
    apply Finset.sum_congr rfl
    intro i h
    exact factor _ _ (mul_nonneg (hw i h) (Real.rpow_nonneg (hs i h).le _)) hq
  rw [h1,h2]

theorem survive {ι : Type} (U : Finset ι) (w s : ι → ℝ)
    (hw : ∀ i ∈ U, 0 ≤ w i) (hs : ∀ i ∈ U, 0 < s i)
    {p q k t A B d : ℝ} (hpq : Real.HolderConjugate p q) (cancel : k*q = t*p)
    (hn : (∑ i ∈ U, w i*s i^(-k)) ≤ A) (ht : (∑ i ∈ U, w i*s i^t) ≤ B)
    (h : A^(1/p)*B^(1/q) < d) :
    0 < d - ∑ i ∈ U, w i := by
  have ha : 0 ≤ ∑ i ∈ U, w i*s i^(-k) := Finset.sum_nonneg
    fun i h' => mul_nonneg (hw i h') (Real.rpow_nonneg (hs i h').le _)
  have hb : 0 ≤ ∑ i ∈ U, w i*s i^t := Finset.sum_nonneg
    fun i h' => mul_nonneg (hw i h') (Real.rpow_nonneg (hs i h').le _)
  have hp := hpq.pos
  have hq := hpq.symm.pos
  apply sub_pos.mpr
  refine lt_of_le_of_lt (le_trans (interpolate U w s hw hs hpq cancel) ?_) h
  exact mul_le_mul (Real.rpow_le_rpow ha hn (by positivity))
    (Real.rpow_le_rpow hb ht (by positivity)) (by positivity)
    (Real.rpow_nonneg (ha.trans hn) _)

end AbelianArtinAllG.CriticalWindow

#print axioms AbelianArtinAllG.CriticalWindow.interpolate
#print axioms AbelianArtinAllG.CriticalWindow.survive
