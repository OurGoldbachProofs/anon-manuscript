import CondensedAnalytic.OperatorIdeals.C1Limit
import CondensedAnalytic.OperatorIdeals.C1Block

/-! The constant for arbitrary decompositions, on the nonempty domains of
the three Grothendieck quasi-norms. -/
noncomputable section
namespace CondensedAnalytic.OperatorIdeals.C1
open CondensedAnalytic.LiquidTheory.Price CondensedAnalytic.LiquidTheory.Approx CondensedAnalytic.LiquidTheory.ProductIdeal CondensedAnalytic.LiquidTheory.Spectrum CondensedAnalytic.LiquidTheory.Rigidity
set_option maxRecDepth 8192

lemma mul_inf {S : Set ℝ} {C B : ℝ} (h : S.Nonempty) (hc : 0 ≤ C)
    (hb : ∀ z ∈ S, B ≤ C*z) : B ≤ C*sInf S := by
  rcases hc.eq_or_lt with e|h'
  · obtain ⟨z,hz⟩ := h
    simpa only [← e,zero_mul] using hb z hz
  rw [← div_le_iff₀' h']
  exact le_csInf h fun z hz => (div_le_iff₀' h').mpr (hb z hz)

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [CompleteSpace F] [CompleteSpace G]
  {A : E →L[ℝ] F} {D : F →L[ℝ] G}

theorem improved_cube : improved^3 = (27/16)*(1-1/10^120)^3 := by
  rw [improved,mul_pow,K,root_cube (by norm_num)]

theorem strict_constant : improved^3 < 27/16 := by rw [improved_cube]; norm_num

theorem output_nonempty (ha : (prices A (1/2)).Nonempty) (hd : (prices D (1/2)).Nonempty) :
    (prices (D.comp A) (1/3)).Nonempty := by
  obtain ⟨_,f,s,h₁,h₂,_⟩ := ha
  obtain ⟨_,g,t,h₃,h₄,_⟩ := hd
  obtain ⟨θ,z,hs,hm,_⟩ := coarse h₁ h₃ h₂ h₄
  exact ⟨_,θ,z,hs,hm,rfl⟩

theorem upper (ha : (prices A (1/2)).Nonempty) (hd : (prices D (1/2)).Nonempty) :
    nu (D.comp A) (1/3) ≤ (27/16)*(1-1/10^120)^3 * nu A (1/2) * nu D (1/2) := by
  rw [← improved_cube]
  have h : 0 ≤ improved^3 := pow_nonneg improved_gt.le _
  apply mul_inf hd (mul_nonneg h (le_csInf ha (prices_nn _ _)))
  rintro _ ⟨ψ,t,hg,ht,rfl⟩
  rw [mul_right_comm]
  apply mul_inf ha (mul_nonneg h (magnitude_nn _ (size_nn _ _)))
  rintro _ ⟨φ,s,hf,hs,rfl⟩
  rw [mul_right_comm]
  exact compose_le hf hg hs ht

theorem ratio (ha : (prices A (1/2)).Nonempty) (hd : (prices D (1/2)).Nonempty)
    (h : 0 < nu A (1/2) * nu D (1/2)) :
    nu (D.comp A) (1/3) / (nu A (1/2) * nu D (1/2)) ≤ (27/16)*(1-1/10^120)^3 := by
  rw [div_le_iff₀ h,← mul_assoc]
  exact upper ha hd

theorem lower :
    ∃ (A : Source →L[ℝ] Target) (D : Target →L[ℝ] Target),
      (prices A (1/2)).Nonempty ∧ (prices D (1/2)).Nonempty ∧
      0 < nu A (1/2) * nu D (1/2) ∧
      (103071981/100000000:ℝ) < nu (D.comp A) (1/3) / (nu A (1/2) * nu D (1/2)) := by
  let A := op (4741^2) (3046^2) probeA
  let D := op (4741^2) (3046^2) probeB
  let W : ℝ := (4741+3046)^2
  have hA : bounded A W := by
    refine op_bound (by norm_num) (by norm_num) _ fun i =>
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero x (two i)).trans_eq (one_mul _).symm
  have hD : bounded D W := by
    refine op_bound (by norm_num) (by norm_num) _ fun i =>
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    have h := out_sum two x
    rw [Fin.sum_univ_two] at h
    rw [one_mul,probeB_apply,Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    split <;> simpa using h
  obtain ⟨φ,s,hf,hs,ha⟩ := hA
  obtain ⟨ψ,t,hg,ht,hd⟩ := hD
  have h₁ : (prices A (1/2)).Nonempty := ⟨_,φ,s,hf,hs,rfl⟩
  have h₂ : (prices D (1/2)).Nonempty := ⟨_,ψ,t,hg,ht,rfl⟩
  have h₃ : (103071981/100000000:ℝ) * W^2 < nu (D.comp A) (1/3) := by
    refine rational_price.trans_le (le_csInf (output_nonempty h₁ h₂) ?_)
    rintro _ ⟨f,y,hp,hm,rfl⟩
    exact output_lower (A := 4741^2) (B := 3046^2) (by norm_num) (by norm_num) hp hm
  have h₄ : 0 < nu A (1/2) * nu D (1/2) := by
    have hw := upper h₁ h₂
    rw [← improved_cube,mul_assoc] at hw
    exact pos_of_mul_pos_right ((by unfold W; norm_num : (0:ℝ) < 103071981/100000000 * W^2).trans
      (h₃.trans_le hw)) (pow_nonneg improved_gt.le _)
  refine ⟨A,D,h₁,h₂,h₄,(lt_div_iff₀ h₄).mpr (lt_of_le_of_lt ?_ h₃)⟩
  rw [sq]
  refine mul_le_mul_of_nonneg_left (mul_le_mul
    ((csInf_le ⟨0,prices_nn A _⟩ ⟨φ,s,hf,hs,rfl⟩).trans ha)
    ((csInf_le ⟨0,prices_nn D _⟩ ⟨ψ,t,hg,ht,rfl⟩).trans hd)
    (le_csInf h₂ (prices_nn D _)) (by unfold W; positivity)) (by norm_num)

end CondensedAnalytic.OperatorIdeals.C1
