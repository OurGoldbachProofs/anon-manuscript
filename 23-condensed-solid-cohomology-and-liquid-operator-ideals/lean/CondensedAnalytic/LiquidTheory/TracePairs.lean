import CondensedAnalytic.LiquidTheory.GreedyPairs
import CondensedAnalytic.LiquidTheory.LiquidApprox
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Two Bessel inequalities give a dimension-free sum of approximation
numbers, including noncompact inputs prior to the trace hypothesis. -/
noncomputable section
open Module Submodule InnerProductSpace Finset
open scoped RealInnerProductSpace
namespace CondensedAnalytic.LiquidTheory.Approx
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {T : E →L[ℝ] F} {n : ℕ} {t : ℝ}

def FrameBound (T : E →L[ℝ] F) (M : ℝ) : Prop :=
  ∀ n (u : Fin n → E) (v : Fin n → F), Orthonormal ℝ u → Orthonormal ℝ v →
    ∑ i, ⟪v i,T (u i)⟫ ≤ M

theorem FrameBound.partial {M : ℝ} (h : FrameBound T M) (n : ℕ) :
    ∑ i ∈ range n, an T i ≤ M := by
  induction n with
  | zero => simpa using h 0 0 0 (Orthonormal.of_isEmpty _) (Orthonormal.of_isEmpty _)
  | succ n ih =>
    by_cases ht : 0 < an T n
    · apply le_of_forall_sub_le
      intro ε hε
      let d := ε / (n+1 : ℝ)
      have hd : 0 < d := by unfold d; positivity
      let r := fun i => max 0 (an T i - d)
      have hr (i : ℕ) (hi : i < n+1) : r i < an T i :=
        max_lt (ht.trans_le (an_anti T (Nat.le_of_lt_succ hi))) (sub_lt_self _ hd)
      obtain ⟨u,v,hu,hv,_,hf⟩ := frames T r (fun _ => le_max_left _ _) (n+1) hr
      refine le_trans ?_ (hf.trans (h _ u v hu hv))
      have he : ∑ _i ∈ range (n+1), d = ε := by
        rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add_one]
        exact mul_div_cancel₀ _ (by positivity)
      rw [← he,← sum_sub_distrib]
      exact sum_le_sum fun _ _ => le_max_right _ _
    · rw [sum_range_succ, le_antisymm (le_of_not_gt ht) (an_nonneg _ _), add_zero]
      exact ih

lemma dual_bessel [CompleteSpace E] (u : Fin n → E) (hu : Orthonormal ℝ u)
    (φ : E →L[ℝ] ℝ) : ∑ i, (φ (u i)) ^ 2 ≤ ‖φ‖ ^ 2 := by
  obtain ⟨x,rfl⟩ := (InnerProductSpace.toDual ℝ E).surjective φ
  rw [LinearIsometryEquiv.norm_map]
  have h := hu.sum_inner_products_le (s := univ) x
  simpa only [toDual_apply_apply,Real.norm_eq_abs,sq_abs,real_inner_comm x] using h

lemma bessel_pair [CompleteSpace E] (u : Fin n → E) (v : Fin n → F)
    (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) (φ : E →L[ℝ] ℝ) (y : F) :
    ∑ i, ⟪v i,φ (u i) • y⟫ ≤ ‖φ‖ * ‖y‖ := by
  have hy : ∑ i, ⟪v i,y⟫ ^ 2 ≤ ‖y‖ ^ 2 := by
    simpa only [Real.norm_eq_abs,sq_abs] using hv.sum_inner_products_le (s := univ) y
  simp only [real_inner_smul_right]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow]
  exact (sum_mul_sq_le_sq_mul_sq univ _ _).trans
    (mul_le_mul (dual_bessel u hu φ) hy (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

theorem finite_pair [CompleteSpace E] (φ : ℕ → E →L[ℝ] ℝ) (y : ℕ → F) (s : Finset ℕ) :
    FrameBound (partialSum φ y s) (∑ i ∈ s, size φ y i) := by
  intro n u v hu hv
  simp only [partialSum, _root_.sum_apply, atoms, ContinuousLinearMap.smulRight_apply, inner_sum]
  rw [sum_comm]
  exact sum_le_sum fun i _ => bessel_pair u v hu hv _ _

theorem series_pair [CompleteSpace E] {φ : ℕ → E →L[ℝ] ℝ} {y : ℕ → F}
    (h : HasSum (atoms φ y) T) (hs : Summable (size φ y)) :
    FrameBound T (∑' i, size φ y i) := by
  intro n u v hu hv
  have ht : Continuous (fun B : E →L[ℝ] F => ∑ i, ⟪v i,B (u i)⟫) := by fun_prop
  exact le_of_tendsto_of_tendsto ((ht.tendsto _).comp h) hs.hasSum
    (Filter.Eventually.of_forall fun s => finite_pair φ y s n u v hu hv)

end CondensedAnalytic.LiquidTheory.Approx
