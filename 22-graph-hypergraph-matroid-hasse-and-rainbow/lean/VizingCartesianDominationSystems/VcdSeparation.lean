import Mathlib.Algebra.BigOperators.Field
import VizingCartesianDominationSystems.VcdGainCone

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

theorem not_gain [Nonempty V] : (0 : V → ℝ) ∉ belowGain G := by
  rintro ⟨w,hw,he⟩
  let s := fun x => ∑ y ∈ ball G x, w y
  obtain ⟨x,_,hx⟩ := Finset.exists_min_image Finset.univ s Finset.univ_nonempty
  have ht : ∑ y, w y < fractional G * s x := sub_pos.mp (he x)
  have hp : 0 < s x := by
    by_contra! h
    exact (not_le_of_gt ht) ((mul_nonpos_of_nonneg_of_nonpos (frac_nonnegative G) h).trans
      (Finset.sum_nonneg fun y _ => hw y))
  have hu : Feasible G (fun y => w y / s x) := by
    refine ⟨fun y => div_nonneg (hw y) hp.le,fun y => ?_⟩
    rw [← Finset.sum_div]
    exact (one_le_div hp).mpr (hx y (Finset.mem_univ _))
  have hi := primal_le G hu
  rw [← Finset.sum_div] at hi
  exact ht.not_ge ((le_div_iff₀ hp).mp hi)

theorem price_functional [Nonempty V] :
    ∃ f : StrongDual ℝ (V → ℝ), 0 < f 1 ∧
      ∀ (w v : V → ℝ), (∀ x, 0 ≤ w x) → (∀ x, v x ≤ gain G w x) → f v ≤ 0 := by
  obtain ⟨f,hf⟩ := geometric_hahn_banach_open_point (gain_convex G) (gain_open G) (not_gain G)
  rw [map_zero] at hf
  have hp : 0 < f 1 := by
    have h := hf (-1) ⟨0,fun _ => le_rfl,fun x => by simp [gain]⟩
    rw [map_neg] at h
    exact neg_lt_zero.mp h
  refine ⟨f,hp,fun w v hw hv => ?_⟩
  by_contra! h
  let r := f v / f 1
  have hr : 0 < r := div_pos h hp
  have he : v - r • (1 : V → ℝ) ∈ belowGain G := by
    refine ⟨w,hw,fun x => ?_⟩
    simp only [Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    exact lt_of_lt_of_le (sub_lt_self _ hr) (hv x)
  have ha := hf _ he
  rw [map_sub,map_smul,smul_eq_mul,show r * f 1 = f v from div_mul_cancel₀ _ hp.ne',
    sub_self] at ha
  exact lt_irrefl _ ha

end VizingCartesianDominationSystems
