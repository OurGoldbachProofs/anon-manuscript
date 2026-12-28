import VizingCartesianDominationSystems.VcdFractional
import Mathlib.Analysis.LocallyConvex.Separation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

noncomputable def gain (w : V → ℝ) (x : V) :=
  fractional G * (∑ y ∈ ball G x, w y) - ∑ y, w y

def belowGain : Set (V → ℝ) :=
  {v | ∃ w : V → ℝ, (∀ x, 0 ≤ w x) ∧ ∀ x, v x < gain G w x}

theorem gain_open : IsOpen (belowGain G) := by
  have e : belowGain G =
      ⋃ w : {f : V → ℝ // ∀ x, 0 ≤ f x}, ⋂ x : V, {v : V → ℝ | v x < gain G w.val x} := by
    ext v
    simp [belowGain]
  rw [e]
  exact isOpen_iUnion fun _ => isOpen_iInter_of_finite fun x =>
    isOpen_lt (continuous_apply x) continuous_const

theorem gain_add (u v : V → ℝ) (a b : ℝ) (x : V) :
    gain G (a • u + b • v) x = a * gain G u x + b * gain G v x := by
  simp only [gain, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

theorem gain_convex : Convex ℝ (belowGain G) := by
  rintro u ⟨f,hf,hu⟩ v ⟨g,hg,hv⟩ a b ha hb he
  refine ⟨a • f + b • g,fun x => add_nonneg (mul_nonneg ha (hf x))
    (mul_nonneg hb (hg x)),fun x => ?_⟩
  rw [gain_add,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  rcases ha.eq_or_lt with rfl|hp
  · simp [show b = 1 by linarith, hv x]
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hu x) hp)
      (mul_le_mul_of_nonneg_left (hv x).le hb)

end VizingCartesianDominationSystems
