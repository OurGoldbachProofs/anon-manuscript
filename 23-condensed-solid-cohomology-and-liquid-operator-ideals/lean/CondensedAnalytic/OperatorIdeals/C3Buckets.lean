import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic

/-! Finite half-nuclear presentations, normalized bucket expansions and their cost. -/
noncomputable section
open Finset
namespace CondensedAnalytic.OperatorIdeals.C3

variable {ι : Type} [Fintype ι]

def HalfCost (M : ι → ι → ℝ) (u : ℝ) : Prop :=
  ∃ (τ : Type) (_ : Fintype τ) (x y : τ → ι → ℝ),
    (∀ i j, M i j = ∑ t, y t i * x t j) ∧
      (∑ t, Real.sqrt (‖x t‖ * ∑ i, |y t i|))^2 ≤ u

variable {M N : ι → ι → ℝ} {a b : ℝ}

theorem HalfCost.mono (ha : HalfCost M a) (h : a ≤ b) : HalfCost M b := by
  obtain ⟨τ,ft,x,y,he,hb⟩ := ha
  exact ⟨τ,ft,x,y,he,hb.trans h⟩

theorem HalfCost.neg (ha : HalfCost M a) : HalfCost (-M) a := by
  obtain ⟨τ,ft,x,y,he,hb⟩ := ha
  refine ⟨τ,ft,fun t => -x t,y,?_,?_⟩
  · intro i j
    simp only [Pi.neg_apply,he,mul_neg,sum_neg_distrib]
  simpa only [norm_neg] using hb

theorem HalfCost.append {k : ℝ} (hk : 0 < k) (ha : HalfCost M (k*a))
    (hb : HalfCost N b) : HalfCost (M+N) ((k+1)*(a+b)) := by
  obtain ⟨τ,ft,x,y,he,hx⟩ := ha
  obtain ⟨υ,fu,u,v,hf,hu⟩ := hb
  refine ⟨τ ⊕ υ,inferInstance,Sum.elim x u,Sum.elim y v,?_,?_⟩
  · intro i j
    simp only [Pi.add_apply,he,hf,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  apply mul_le_mul_iff_right₀ hk |>.mp
  let X := ∑ t, Real.sqrt (‖x t‖ * ∑ i, |y t i|)
  let Y := ∑ t, Real.sqrt (‖u t‖ * ∑ i, |v t i|)
  change k*(X+Y)^2 ≤ k*((k+1)*(a+b))
  change X^2 ≤ k*a at hx
  change Y^2 ≤ b at hu
  have hkp : 0 ≤ k+1 := by positivity
  linarith only [mul_le_mul_of_nonneg_left hx hkp,
    mul_le_mul_of_nonneg_left hu (mul_nonneg hk.le hkp),sq_nonneg (X-k*Y)]

variable {κ β : Type} [Fintype β]

def bucket [Fintype κ] (f : κ → ι → β) (u : κ → β → ι → ℝ) (i h : ι) :=
  (Fintype.card κ : ℝ)⁻¹ * ∑ k, u k (f k i) h

lemma bucket_mass [DecidableEq β] (f : κ → ι → β) (k : κ) :
    ∑ z, ∑ i, |if f k i = z then (1 : ℝ) else 0| = Fintype.card ι := by
  rw [sum_comm]
  simp [apply_ite abs]

theorem bucket_cost [Fintype κ] [Nonempty κ] (f : κ → ι → β) (u : κ → β → ι → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hu : ∀ k z h, |u k z h| ≤ c) :
    HalfCost (bucket f u) (Fintype.card κ * (Fintype.card β : ℝ) * Fintype.card ι * c) := by
  classical
  let m : ℝ := Fintype.card κ
  have hm : 0 < m := by unfold m; positivity
  let x (t : κ × β) := m⁻¹ • u t.1 t.2
  let y (t : κ × β) (i : ι) : ℝ := if f t.1 i = t.2 then 1 else 0
  refine ⟨κ × β,inferInstance,x,y,?_,?_⟩
  · intro i j
    rw [Fintype.sum_prod_type,bucket,mul_sum]
    apply sum_congr rfl
    intro k _
    simp [x,y,m]
  let w (t : κ × β) := ‖x t‖ * ∑ i, |y t i|
  have hw (t) : 0 ≤ w t := by unfold w; positivity
  have hx (t) : ‖x t‖ ≤ m⁻¹*c := by
    rw [show x t = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hm)]
    refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hc).mpr fun j => ?_)
      (inv_pos.mpr hm).le
    rw [Real.norm_eq_abs]
    exact hu _ _ _
  have hw' : ∑ t, w t ≤ Fintype.card ι * c := by
    calc
      _ ≤ ∑ t : κ × β, m⁻¹*c * ∑ i, |y t i| :=
        sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hx t)
          (sum_nonneg fun _ _ => abs_nonneg _)
      _ = _ := by
        rw [← mul_sum,Fintype.sum_prod_type]
        simp only [y,bucket_mass,sum_const,card_univ,nsmul_eq_mul]
        change m⁻¹*c*(m*_) = _
        field_simp
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : κ × β => (1:ℝ)) (fun t => Real.sqrt (w t))
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_prod,
    Nat.cast_mul,Real.sq_sqrt (hw _)] at h
  rw [mul_assoc _ (Fintype.card ι : ℝ)]
  exact h.trans (mul_le_mul_of_nonneg_left hw' (by positivity))

theorem direct_cost [DecidableEq ι] (u : ι → ι → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hu : ∀ i h, |u i h| ≤ c) :
    HalfCost u ((Fintype.card ι : ℝ)^2 * c) := by
  have h := bucket_cost (fun (_ : Unit) i => i) (fun _ i => u i) hc (fun _ => hu)
  have he : bucket (fun (_ : Unit) i => i) (fun _ i => u i) = u := by
    funext i j
    simp [bucket]
  simpa [he,sq] using h

end CondensedAnalytic.OperatorIdeals.C3
