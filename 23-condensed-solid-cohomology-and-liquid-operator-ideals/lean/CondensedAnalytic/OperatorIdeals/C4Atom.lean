import CondensedAnalytic.OperatorIdeals.C4AtomHash
import CondensedAnalytic.OperatorIdeals.C3GeoError

/-! A three-dimensional pencil of linear tests. Averaging the centered
collision kernel over a vector space (including zero) recovers equality
of the restricted functionals exactly. -/
noncomputable section
open CondensedAnalytic.OperatorIdeals.C3 Module Finset
open scoped Classical
namespace CondensedAnalytic.OperatorIdeals.Further
variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    [Fintype V]

lemma zero_count {f : V →ₗ[ZMod p] ZMod p} (hf : f ≠ 0) :
    p * (univ.filter (fun y => f y = 0)).card = Fintype.card V := by
  have h : ∃ x, f x ≠ 0 := by
    by_contra! hh
    exact hf (LinearMap.ext hh)
  obtain ⟨x,hx⟩ := h
  have he (t : ZMod p) : (∑ y, if f (y+t • x) = 0 then 1 else 0) =
      (univ.filter fun y => f y = 0).card := by
    rw [card_filter]
    exact Equiv.sum_comp (Equiv.addRight (t • x)) fun y => if f y = 0 then 1 else 0
  calc
    _ = ∑ _ : ZMod p, (univ.filter fun y => f y = 0).card := by simp [ZMod.card]
    _ = ∑ t : ZMod p, ∑ y, if f (y+t • x) = 0 then 1 else 0 :=
      (sum_congr rfl fun i _ => he i).symm
    _ = ∑ _ : V, 1 := by
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      simp only [map_add,map_smul,smul_eq_mul,add_comm (f y),mul_comm _ (f x)]
      exact Quad.affine_count _ _ hx
    _ = _ := by simp

theorem centered_average (hp : 3 ≤ p) (f g : V →ₗ[ZMod p] ZMod p) :
    (Fintype.card V:ℝ)⁻¹ * ∑ y, mark p (f y) (g y) = if f = g then 1 else 0 := by
  by_cases h : f = g
  · subst g
    simp [mark,Fintype.card_ne_zero]
  have hc := zero_count (sub_ne_zero.mpr h)
  simp only [LinearMap.sub_apply,sub_eq_zero] at hc
  rw [mark_sum hp _ f g, card_univ,← Nat.cast_mul, hc,sub_self,zero_div,mul_zero,ite_eq_right h]

theorem atom {p : ℕ} [Fact p.Prime] {E : Type} [AddCommGroup E]
    [Module (ZMod p) E] [Fintype E] [DecidableEq E] {ι : Type} [Fintype ι]
    (hp : 3 ≤ p) (W : Submodule (ZMod p) E) (hw : finrank (ZMod p) W = 3)
    (f : ι → E →ₗ[ZMod p] ZMod p) :
    HalfCost (fun i j => (Fintype.card W:ℝ)⁻¹ * ∑ y : W, mark p (f i y.val) (f j y.val))
      (16*(Fintype.card ι:ℝ)*(p:ℝ)^2) := by
  let b := finBasisOfFinrankEq _ _ hw
  let g i := (f i).domRestrict W
  let z : ι → Triple p := fun i m => g i (b m)
  have he : (fun i j => (Fintype.card W:ℝ)⁻¹ * ∑ y : W, mark p (f i y.val) (f j y.val)) =
      fun i j => if z i = z j then 1 else 0 := by
    funext i j
    have hz : g i = g j ↔ z i = z j := by
      constructor
      · intro hg
        simp [z,hg]
      · exact fun h => b.ext fun r => congrFun h r
    exact (centered_average hp (g i) (g j)).trans (if_congr hz rfl rfl)
  rw [he]
  exact (triple_cost z).mono
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
      (Nat.cast_nonneg _)) (sq_nonneg _))

end CondensedAnalytic.OperatorIdeals.Further
