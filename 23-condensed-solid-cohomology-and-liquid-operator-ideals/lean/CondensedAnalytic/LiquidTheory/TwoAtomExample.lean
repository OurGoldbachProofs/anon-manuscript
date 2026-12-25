import CondensedAnalytic.LiquidTheory.SignEntries
import CondensedAnalytic.LiquidTheory.CubicPrice

/-! A counterexample to a multiplicative constant of one in the
composition estimate, in ordinary real Banach spaces. -/
noncomputable section
open CondensedAnalytic.LiquidTheory.Rigidity CondensedAnalytic.LiquidTheory.Mixed CondensedAnalytic.LiquidTheory.Approx CondensedAnalytic.LiquidTheory.Spectrum CondensedAnalytic.LiquidTheory.ProductIdeal
open scoped ENNReal
namespace CondensedAnalytic.LiquidTheory.Price
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def two : Fin 2 ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩

def weight (i : Fin 2) : ℝ := if i = 0 then 9 else 4

def out (i : Fin 2) : Target := lp.single 1 (two i) (weight i)

def build (φ : Fin 2 → E →L[ℝ] ℝ) : E →L[ℝ] Target :=
  ∑ i, (φ i).smulRight (out i)

lemma build_apply (φ : Fin 2 → E →L[ℝ] ℝ) (x : E) (i : Fin 2) :
    build φ x (two i) = φ i x * weight i := by
  simp only [build,_root_.sum_apply,ContinuousLinearMap.smulRight_apply,lp.coeFn_sum,
    Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,out,smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [lp.single_apply_self]
  · intro j _ h
    rw [lp.single_apply_ne _ _ _ (fun he => h.symm (two.injective he)),mul_zero]
  simp

def First (T : E →L[ℝ] Target) :=
  ∃ (φ : ℕ → E →L[ℝ] ℝ) (y : ℕ → Target), HasSum (atoms φ y) T ∧
    Moment (size φ y) (1/2) ∧ magnitude (1/2) (size φ y) ≤ 25

lemma first (φ : Fin 2 → E →L[ℝ] ℝ) (h : ∀ i, ‖φ i‖ ≤ 1) : First (build φ) := by
  let g (n) := size (padded φ) (padded out) n ^ ((1:ℝ)/2)
  have hs : HasSum g (∑ i : Fin 2, g i) := by
    rw [Fin.sum_univ_eq_sum_range]
    refine hasSum_sum_of_ne_finset_zero fun i hi => ?_
    have he := Nat.le_of_not_gt (Finset.mem_range.not.mp hi)
    simp [g,size,padded_zero _ he,Real.zero_rpow]
  have hg (i : Fin 2) : g i ≤ Real.sqrt (weight i) := by
    simp only [g,size,padded_val,← Real.sqrt_eq_rpow]
    apply Real.sqrt_le_sqrt
    rw [out,lp.norm_single zero_lt_one,Real.norm_eq_abs,abs_of_nonneg
      (show 0 ≤ weight i by unfold weight; split <;> norm_num)]
    exact mul_le_of_le_one_left (by unfold weight; split <;> norm_num) (h i)
  have hw : (∑ i : Fin 2, Real.sqrt (weight i)) = 5 := by
    rw [Fin.sum_univ_two]
    have h9 : Real.sqrt 9 = 3 := by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
    have h4 : Real.sqrt 4 = 2 := by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
    norm_num [weight,h9,h4]
  refine ⟨_,_,pad_sum φ out,hs.summable,?_⟩
  have hl := hs.tsum_eq.trans_le ((Finset.sum_le_sum fun i _ => hg i).trans_eq hw)
  have hn : 0 ≤ ∑' i, g i := tsum_nonneg fun i => Real.rpow_nonneg (size_nn _ _ _) _
  change (∑' i, g i) ^ (((1:ℝ)/2)⁻¹) ≤ 25
  rw [show ((1:ℝ)/2)⁻¹ = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  exact (pow_le_pow_left₀ hn hl 2).trans (by norm_num)

def probeA (i : Fin 2) : Source →L[ℝ] ℝ := coord ∞ (two i)

def probeB (i : Fin 2) : Target →L[ℝ] ℝ :=
  coord 1 (two 0) + (if i = 0 then (1:ℝ) else -1) • coord 1 (two 1)

lemma source_small : First (build probeA) :=
  first _ (fun i => ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x =>
    (lp.norm_apply_le_norm ENNReal.top_ne_zero x (two i)).trans_eq (one_mul _).symm))

lemma probeB_apply (i : Fin 2) (x : Target) :
    probeB i x = x (two 0) + (if i = 0 then (1:ℝ) else -1) * x (two 1) := rfl

lemma target_small : First (build probeB) := by
  apply first
  intro i
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  have h := out_sum two x
  rw [Fin.sum_univ_two] at h
  rw [one_mul,probeB_apply,Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  split <;> simpa using h

def result := (build probeB).comp (build probeA)

lemma probeA_axis (i j : Fin 2) : probeA j (axis (two i)) = if j = i then 1 else 0 := by
  change lp.single (E := fun _ : ℕ => ℝ) ∞ (two i) 1 (two j) = _
  split
  · rename_i h; rw [h,lp.single_apply_self]
  · rename_i h; rw [lp.single_apply_ne _ _ _ (fun he => h (two.injective he))]

lemma result_entry (i j : Fin 2) :
    entry two two (i,j) result = if i = 0 then (if j = 0 then 81 else 36)
      else (if j = 0 then 36 else -16) := by
  change build probeB (build probeA (axis (two i))) (two j) = _
  rw [build_apply,probeB_apply,build_apply,build_apply,probeA_axis,probeA_axis]
  fin_cases i <;> fin_cases j <;> norm_num [weight]

end CondensedAnalytic.LiquidTheory.Price
