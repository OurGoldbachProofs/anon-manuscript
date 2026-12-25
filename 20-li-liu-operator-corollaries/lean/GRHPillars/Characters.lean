module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

public import GRHPillars.Statements
public import GRHPillars.SharpSum

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars
noncomputable section
open scoped Classical

def SharpPrefix (C : ℝ) : Prop :=
  ∀ (X Y : ℝ), 8 ≤ X → X ≤ Y → ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ Y →
    ∀ χ : DirichletCharacter ℂ q, ∀ x ∈ Set.Icc (X/8) (2*X), 2 ≤ x →
      ‖Sharp.cumul (charCoeff χ) x‖ ≤ C * Real.sqrt X * Sharp.L Y ^ 2

namespace Sharp

theorem separate_zero (a : ℕ → ℂ) (x : ℝ) :
    cumul a x = a 0 + ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n := by
  rw [cumul, ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le _),
    Finset.sum_insert (by simp), zero_add]

theorem scale_budget {C T U : ℝ} (hC : 1 ≤ C) (hT : 4 ≤ T) (hU : T ≤ U) :
    1 ≤ C * Real.sqrt T * L U ^ 2 := by
  have hl : 1 ≤ L U := (Real.le_log_iff_exp_le (by linarith : 0 < 3 * U)).mpr
    (Real.exp_one_lt_three.le.trans (by linarith))
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC (Real.one_le_sqrt.mpr (by linarith))) (one_le_pow₀ hl)

/-- Use the scale 4x to cover every x ≥ 2. Allow one unit of discrepancy at zero. -/
theorem prefix_change_scale {C T U x : ℝ} (hC : 1 ≤ C) (h : SharpPrefix C)
    (hT : 4 ≤ T) (hU : T ≤ U) (hx : 2 ≤ x) (hxt : x ≤ T)
    {q : ℕ} [NeZero q] (hq : (q : ℝ) ≤ U) (χ : DirichletCharacter ℂ q) :
    ‖cumul (charCoeff χ) x‖ + 1 ≤ (100*C) * Real.sqrt T * L U ^ 2 := by
  have hb := scale_budget hC hT hU
  have hc : 0 ≤ C := by linarith
  have hu : 0 < U := by linarith
  have he := h (4*x) (4*U) (by linarith) (by linarith) q (by linarith)
    χ x ⟨by linarith, by linarith⟩ hx
  have hr : Real.sqrt (4*x) ≤ 2 * Real.sqrt T := by
    rw [Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by norm_num]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxt) (by norm_num)
  have hl : L (4*U) ≤ 2 * L U := by
    calc
      _ ≤ Real.log ((3*U)^2) := Real.log_le_log (by positivity) (by nlinarith)
      _ = _ := by rw [Real.log_pow, Nat.cast_ofNat, L]
  have hs : 0 ≤ L (4*U) := Real.log_nonneg (by linarith)
  calc
    _ ≤ C * (2 * Real.sqrt T) * (2 * L U)^2 + 1 := by
      apply add_le_add_left
      exact he.trans (mul_le_mul (mul_le_mul_of_nonneg_left hr hc)
        (pow_le_pow_left₀ hs hl 2) (sq_nonneg _) (by positivity))
    _ ≤ _ := by linarith only [hb]

end Sharp

open Sharp

theorem character_bound_of_prefix {C : ℝ} (hC : 1 ≤ C) (h : SharpPrefix C) :
    CharacterBound (100*C) := by
  intro N q x _ hN hq hx χ
  have hN' : 4 ≤ (N : ℝ) := by exact_mod_cast hN
  by_cases h2 : 2 ≤ x
  · have hp := prefix_change_scale hC h hN' le_rfl
      (show 2 ≤ (x : ℝ) by exact_mod_cast h2) (by exact_mod_cast hx)
      (by exact_mod_cast hq) χ
    rw [separate_zero, Nat.floor_natCast] at hp
    have hz : ‖charCoeff χ 0‖ ≤ 1 := by
      by_cases he : χ = 1 <;> simp [charCoeff, he]
    refine le_trans ?_ hp
    rw [add_comm (charCoeff χ 0)]
    exact (norm_le_norm_sub_add _ (-(charCoeff χ 0))).trans
      (by rw [sub_neg_eq_add, norm_neg]; exact add_le_add le_rfl hz)
  have hb : 1 ≤ 100*C * Real.sqrt N * L N ^ 2 := scale_budget (by linarith) hN' le_rfl
  refine le_trans ?_ hb
  have hx1 : x ≤ 1 := by omega
  interval_cases x
  · simp
  · by_cases he : χ = 1 <;> simp [charCoeff, he]

/-- Character sum with the principal main term, allowing q larger than the real endpoint. -/
theorem psi_character_of_prefix {C : ℝ} (hC : 1 ≤ C) (h : SharpPrefix C)
    (x : ℝ) (hx : 4 ≤ x) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) -
      (if χ = 1 then (1:ℂ) else 0) * (x:ℂ)‖ ≤
      (100*C) * Real.sqrt x * Real.log (3 * (q:ℝ) * x)^2 := by
  have hq : (1:ℝ) ≤ q := by exact_mod_cast Nat.pos_of_neZero q
  have hp := prefix_change_scale hC h hx
    (show x ≤ (q : ℝ) * x by nlinarith) (by linarith) le_rfl (by nlinarith) χ
  rw [cumul_eq, separate_zero, show twist χ 0 = 0 by simp [twist], zero_add, L,
    ← mul_assoc] at hp
  let δ : ℂ := if χ = 1 then 1 else 0
  have hf : ‖δ‖ ≤ 1 := by unfold δ; split <;> simp
  have hr : ‖((⌊x⌋₊:ℂ)+1) - (x:ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [Nat.floor_le (by linarith : 0 ≤ x), Nat.lt_floor_add_one x]
  let A := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, twist χ n
  change ‖A - δ * (x:ℂ)‖ ≤ _
  rw [show A - δ * (x:ℂ) =
    A - δ * ((⌊x⌋₊:ℂ)+1) + δ * (((⌊x⌋₊:ℂ)+1) - (x:ℂ)) by ring]
  refine (norm_add_le _ _).trans (le_trans (add_le_add le_rfl ?_) hp)
  rw [norm_mul]
  exact (mul_le_mul hf hr (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

end
end GRHPillars
