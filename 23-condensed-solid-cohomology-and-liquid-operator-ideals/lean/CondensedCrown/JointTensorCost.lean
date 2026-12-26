import CondensedZenith.DirectExponent
import CondensedDeep.IdentityPullback

/-! Tensor products of real half-cost certificates and the finite identity bound. -/

noncomputable section
open Module Finset CondensedDeep
open CondensedAnalytic.OperatorIdeals.C3 CondensedApex.Projection
open scoped Classical
namespace CondensedCrown.Joint

variable {D E : Type} [Fintype D] [Fintype E] {a b : ℝ}

theorem tensor_cost {M : D → D → ℝ} {N : E → E → ℝ} (hM : HalfCost M a) (hN : HalfCost N b) :
    HalfCost (fun i j : D × E => M i.1 j.1 * N i.2 j.2) (a*b) := by
  obtain ⟨τ,ft,x,y,hx,hc⟩ := hM
  obtain ⟨υ,fu,z,w,hz,hd⟩ := hN
  let f (t : τ × υ) (i : D × E) := x t.1 i.1 * z t.2 i.2
  let g (t : τ × υ) (i : D × E) := y t.1 i.1 * w t.2 i.2
  refine ⟨τ × υ,inferInstance,f,g,?_,?_⟩
  · intro i j
    change M i.1 j.1 * N i.2 j.2 = _
    rw [hx,hz,Fintype.sum_prod_type,Fintype.sum_mul_sum]
    exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by dsimp [f,g]; ring
  let P (s : τ) := ‖x s‖ * ∑ i, |y s i|
  let Q (t : υ) := ‖z t‖ * ∑ j, |w t j|
  have heq (s : τ) (t : υ) :
      Real.sqrt (‖f (s,t)‖ * ∑ i, |g (s,t) i|) ≤ Real.sqrt (P s) * Real.sqrt (Q t) := by
    rw [← Real.sqrt_mul (show 0 ≤ P s by unfold P; positivity)]
    apply Real.sqrt_le_sqrt
    have hn : ‖f (s,t)‖ ≤ ‖x s‖ * ‖z t‖ := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      rintro ⟨i,j⟩
      change ‖x s i * z t j‖ ≤ ‖x s‖ * ‖z t‖
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm _ _) (norm_le_pi_norm _ _)
        (norm_nonneg _) (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_right hn (sum_nonneg fun _ _ => abs_nonneg _)).trans_eq ?_
    simp only [Fintype.sum_prod_type,g,abs_mul,← Fintype.sum_mul_sum,P,Q]
    ring
  rw [Fintype.sum_prod_type]
  refine (pow_le_pow_left₀ (by positivity) (sum_le_sum fun s _ =>
    sum_le_sum fun t _ => heq s t) 2).trans ?_
  rw [← Fintype.sum_mul_sum,mul_pow]
  exact mul_le_mul hc hd (sq_nonneg _) ((sq_nonneg _).trans hc)

lemma compress_eye [DecidableEq E] [DecidableEq D] (h : HalfCost (eye (ι := E)) a)
    (e : D ↪ E) : HalfCost (eye (ι := D)) a := by
  obtain ⟨τ,ft,x,y,he,hb⟩ := h
  refine ⟨τ,ft,fun t i => x t (e i),fun t i => y t (e i),?_,?_⟩
  · intro i j
    simpa only [eye,e.injective.eq_iff] using he (e i) (e j)
  refine le_trans (pow_le_pow_left₀ (by positivity) (sum_le_sum ?_) 2) hb
  intro t _
  apply Real.sqrt_le_sqrt
  refine mul_le_mul ?_ ?_ (sum_nonneg fun _ _ => abs_nonneg _) (norm_nonneg _)
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm _ _
  have hsub : (∑ i ∈ univ.image e, |y t i|) ≤ ∑ i, |y t i| :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _
  rwa [sum_image e.injective.injOn] at hsub

def recursiveExponent : ℝ := 11/7+1/10000

theorem tensor_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ m : ℕ, 1 ≤ m →
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (u : ℝ),
      m ≤ Fintype.card D ∧ 0 ≤ u ∧ HalfCost (eye (ι := D)) u ∧
      u ≤ c*(m:ℝ)^recursiveExponent := by
  have h : Tensor.expn < 2-(2-recursiveExponent) := by
    unfold recursiveExponent
    linarith only [CondensedZenith.Direct.finite_exponent]
  simpa only [sub_sub_cancel] using Tensor.tensor _ h

def tensorConstant : ℝ := tensor_bound.choose

lemma tensorConstant_nonneg : 0 ≤ tensorConstant := tensor_bound.choose_spec.1

theorem identity_cost (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] :
    HalfCost (eye (ι := D)) (tensorConstant*(Fintype.card D:ℝ)^recursiveExponent) := by
  obtain ⟨E,ft,de,u,hn,_,hc,hu⟩ := tensor_bound.choose_spec.2 (Fintype.card D) Fintype.card_pos
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hn
  exact (compress_eye hc e).mono hu

end CondensedCrown.Joint
