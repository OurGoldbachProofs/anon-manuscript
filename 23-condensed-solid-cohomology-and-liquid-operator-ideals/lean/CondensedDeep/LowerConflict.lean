import CondensedAnalytic.OperatorIdeals.C1

/-! A scale-independent witness criterion and a rational point near
the crossing of the two optimal decompositions. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
noncomputable section

namespace CondensedDeep
open CondensedAnalytic.OperatorIdeals.C1
open CondensedAnalytic.LiquidTheory.Price CondensedAnalytic.LiquidTheory.Approx
open CondensedAnalytic.LiquidTheory.ProductIdeal CondensedAnalytic.LiquidTheory.Spectrum
open CondensedAnalytic.LiquidTheory.Rigidity

def Exceeds (c : ℝ) : Prop :=
  ∃ (A : Source →L[ℝ] Target) (D : Target →L[ℝ] Target),
    (prices A (1/2)).Nonempty ∧ (prices D (1/2)).Nonempty ∧
    (prices (D.comp A) (1/3)).Nonempty ∧
    0 < nu A (1/2) * nu D (1/2) ∧
    c < nu (D.comp A) (1/3) / (nu A (1/2) * nu D (1/2))

lemma bounded_inf {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E →L[ℝ] Target} {L : ℝ} (h : bounded T L) :
    (prices T (1/2)).Nonempty ∧ 0 ≤ nu T (1/2) ∧ nu T (1/2) ≤ L := by
  obtain ⟨φ,y,h₁,h₂,h₃⟩ := h
  have hm : magnitude (1/2) (size φ y) ∈ prices T (1/2) := ⟨φ,y,h₁,h₂,rfl⟩
  exact ⟨⟨_,hm⟩, le_csInf ⟨_,hm⟩ (prices_nn _ _),
    (csInf_le ⟨0,prices_nn T _⟩ hm).trans h₃⟩

theorem conflict_criterion {a b c : ℝ} (hb : 0 < b) (hab : b ≤ a)
    (hc : 0 < c) (h : c * ((a+b)^2)^2 < (CondensedAnalytic.OperatorIdeals.C1.price (a^2) (b^2))^3) : Exceeds c := by
  let A := op (a^2) (b^2) probeA
  let D := op (a^2) (b^2) probeB
  have ha := hb.trans_le hab
  have hA : bounded A ((a+b)^2) := by
    apply op_bound ha.le hb.le
    intro i
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero x (two i)
  have hD : bounded D ((a+b)^2) := by
    apply op_bound ha.le hb.le
    intro i
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul, probeB_apply, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    have hi := out_sum two x
    rw [Fin.sum_univ_two] at hi
    rw [abs_mul]
    split <;> simpa using hi
  obtain ⟨h₁,_,h₃⟩ := bounded_inf hA
  obtain ⟨h₂,h₄,h₅⟩ := bounded_inf hD
  have hm := output_nonempty h₁ h₂
  have hl : c * ((a+b)^2)^2 < nu (D.comp A) (1/3) := by
    apply h.trans_le
    refine le_csInf hm ?_
    rintro _ ⟨φ,y,hs,ht,rfl⟩
    exact output_lower (sq_pos_of_pos hb) (pow_le_pow_left₀ hb.le hab 2) hs ht
  have hn : 0 < nu A (1/2) * nu D (1/2) := by
    have hu := CondensedAnalytic.OperatorIdeals.C1.upper h₁ h₂
    rw [mul_assoc] at hu
    apply pos_of_mul_pos_right ((lt_trans (by positivity) hl).trans_le hu)
    norm_num
  refine ⟨A,D,h₁,h₂,hm,hn,(lt_div_iff₀ hn).mpr (lt_of_le_of_lt ?_ hl)⟩
  exact mul_le_mul_of_nonneg_left ((mul_le_mul h₃ h₅ h₄ (sq_nonneg _)).trans_eq
    (sq _).symm) hc.le

theorem lower_price :
    (103071981531118598 / 100000000000000000 : ℝ) * ((954911768+613512183)^2)^2 <
      (CondensedAnalytic.OperatorIdeals.C1.price (954911768^2) (613512183^2))^3 := by
  have h : 1840764213934460747678162 / 1000000000000 ≤
      CondensedAnalytic.OperatorIdeals.C1.price (954911768^2) (613512183^2) := by
    apply le_min
    · refine le_trans (b := 1055138074082920922700832 / 1000000000000 +
          785626139851539825898867 / 1000000000000)
        (by norm_num) (add_le_add ?_ ?_) <;> apply rational_root <;> norm_num
    · refine le_trans (b := 1183952453662909283185878 / 1000000000000 +
          656811760271551464492284 / 1000000000000)
        (by norm_num) (add_le_add ?_ ?_) <;> apply rational_root <;> norm_num
  exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) h 3)

theorem lower_composition :
    Exceeds (103071981531118598 / 100000000000000000) :=
  conflict_criterion (by norm_num) (by norm_num) (by norm_num) lower_price

end CondensedDeep
