import CondensedAnalytic.LiquidTheory.Peel

/-! A finite-dimensional lower certificate for every stage of the
compact singular expansion. -/
noncomputable section
open Module Submodule InnerProductSpace Finset
open scoped RealInnerProductSpace
namespace CondensedAnalytic.LiquidTheory.Approx
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {T : E →L[ℝ] F} {n : ℕ} {t : ℝ}

def Lower (T : E →L[ℝ] F) (n : ℕ) (t : ℝ) : Prop :=
  ∃ V : Submodule ℝ E, FiniteDimensional ℝ V ∧ finrank ℝ V = n ∧
    ∀ z ∈ V, t * ‖z‖ ≤ ‖T z‖

theorem lower_zero (T : E →L[ℝ] F) (t : ℝ) : Lower T 0 t :=
  ⟨⊥,inferInstance,finrank_bot _ _,by simp⟩

theorem Lower.le (h : Lower T (n+1) t) : t ≤ an T n := by
  obtain ⟨V,hV,hd,hl⟩ := h
  by_contra! hh
  obtain ⟨A,hA,ha⟩ := an_approx hh
  let f := A.rangeRestrict.toLinearMap.comp V.subtype
  have : FiniteDimensional ℝ A.toLinearMap.range := hA.finite
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    by_contra hn
    have h₀ : A z = 0 := congrArg Subtype.val hz
    have h₁ := (T-A).le_opNorm (z:E)
    rw [_root_.sub_apply, h₀, sub_zero] at h₁
    have hp : 0 < ‖(z : E)‖ := norm_pos_iff.mpr fun he => hn (Subtype.ext he)
    exact (mul_lt_mul_of_pos_right ha hp).not_ge ((hl z z.2).trans h₁)
  have hk := (LinearMap.finrank_le_finrank_of_injective hf).trans
    (show finrank ℝ A.toLinearMap.range ≤ n from finrank_le_of_rank_le hA)
  omega

variable [CompleteSpace E]

lemma lower_extend (h : IsCompactOperator T) (ht : 0 < t) (hT : t ≤ ‖T‖)
    (hl : Lower (peel T) n t) : Lower T (n+1) t := by
  obtain ⟨V,hV,hd,hv⟩ := hl
  have hx := (pivot_top h).norm (norm_pos_iff.mp (ht.trans_le hT))
  have hn : pivot T ∉ V := by
    intro he
    have hw := hv _ he
    rw [hx,peel_kills h,norm_zero,mul_one] at hw
    exact ht.not_ge hw
  have hne : pivot T ≠ 0 := by intro e; simp [e] at hx
  let W := span ℝ {pivot T}
  have hw : Disjoint V W := disjoint_span_singleton_of_notMem hn
  refine ⟨V ⊔ W,inferInstance,?_,?_⟩
  · have hf := finrank_sup_add_finrank_inf_eq V W
    rw [hw.eq_bot,finrank_bot, add_zero,hd,show finrank ℝ W = 1 from finrank_span_singleton hne] at hf
    exact hf
  · intro z hz
    obtain ⟨u,hu,w,hw',rfl⟩ := mem_sup.mp hz
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp hw'
    exact lift_bound h ht hT (hv u hu) a

def residual (T : E →L[ℝ] F) (n : ℕ) : E →L[ℝ] F := peel^[n] T

lemma residual_succ (T : E →L[ℝ] F) (n : ℕ) : residual T (n+1) = peel (residual T n) :=
  Function.iterate_succ_apply' _ _ _

lemma residual_compact (h : IsCompactOperator T) (n : ℕ) : IsCompactOperator (residual T n) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [residual_succ]; exact peel_compact ih

lemma residual_bound (h : IsCompactOperator T) (n : ℕ) : ‖residual T n‖ ≤ ‖T‖ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [residual_succ]; exact (peel_bound (residual_compact h n)).trans ih

theorem lower_residual (h : IsCompactOperator T) (n : ℕ) (ht : 0 < ‖residual T n‖) :
    Lower T (n+1) ‖residual T n‖ := by
  induction n generalizing T with
  | zero => exact lower_extend h ht le_rfl (lower_zero _ _)
  | succ n ih =>
    refine lower_extend h ht (residual_bound h (n+1)) ?_
    rw [show residual T (n+1) = residual (peel T) n from Function.iterate_succ_apply _ _ _] at ht ⊢
    exact ih (peel_compact h) ht

theorem residual_le (h : IsCompactOperator T) (n : ℕ) : ‖residual T n‖ ≤ an T n := by
  rcases (norm_nonneg (residual T n)).eq_or_lt with he|he
  · exact he.ge.trans (an_nonneg _ _)
  exact (lower_residual h n he).le

end CondensedAnalytic.LiquidTheory.Approx
