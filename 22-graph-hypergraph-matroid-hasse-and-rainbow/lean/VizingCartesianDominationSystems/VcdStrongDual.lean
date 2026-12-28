import VizingCartesianDominationSystems.VcdAtomic
import VizingCartesianDominationSystems.VcdSeparation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

theorem atom_bound [Nonempty V] :
    ∃ w, Dual G w ∧ (∑ x, w x) = fractional G := by
  obtain ⟨f,hf,h⟩ := price_functional G
  let w := fun x => fractional G * f (atom x) / f 1
  have hu (x : V) : 0 ≤ f (atom x) := by
    have hi := h 0 (-atom x) (fun _ => le_rfl) (fun y => by
      simpa [gain,atom] using neg_nonpos.mpr (marker_nonneg {x} y))
    rw [map_neg] at hi
    exact neg_nonpos.mp hi
  refine ⟨w,⟨fun x => div_nonneg (mul_nonneg (frac_nonnegative G) (hu x)) hf.le,?_⟩,?_⟩
  · intro x
    have hi := h (atom x) (fractional G • marker (ball G x) - 1) (marker_nonneg _) (by
      intro y
      simp only [gain,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,atom_ball,atom_norm]
      exact le_rfl)
    rw [map_sub,map_smul,smul_eq_mul] at hi
    unfold w
    rw [← Finset.sum_div, ← Finset.mul_sum, ← map_sum, sum_atoms,div_le_iff₀ hf,one_mul]
    exact sub_nonpos.mp hi
  · unfold w
    rw [← Finset.sum_div,← Finset.mul_sum,← map_sum,all_atoms,mul_div_cancel_right₀ _ hf.ne']

theorem dual_optimum : ∃ w, Dual G w ∧ (∑ x, w x) = fractional G := by
  cases isEmpty_or_nonempty V with
  | inr h => exact atom_bound G
  | inl h =>
    have he : gamma G = 0 := Nat.eq_zero_of_le_zero ((cost_card G Finset.univ).trans (by simp))
    have hi := frac_integral G
    rw [he,Nat.cast_zero] at hi
    exact ⟨fun _ => 0,⟨fun _ => le_rfl,fun _ => by simp⟩,by
      simp [le_antisymm hi (frac_nonnegative G)]⟩

end VizingCartesianDominationSystems
