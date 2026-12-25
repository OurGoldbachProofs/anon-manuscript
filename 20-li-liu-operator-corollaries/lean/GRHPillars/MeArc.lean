module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

/- Adapted from CentralZeroDensity (Apache-2.0). Changed namespace and imports. -/

public import GRHPillars.MeParseval
public import GRHPillars.Interfaces

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars.Sharp
noncomputable section
open MeasureTheory Set Filter FourierTransform

def arc (a b : ℝ) (f : ℝ → ℂ) (β : ℝ) := ∫ x in Ioc a b, phase (x*β) * f x

lemma arc_fourier (a b : ℝ) (f : ℝ → ℂ) (β : ℝ) :
    arc a b f β = 𝓕 ((Ioc a b).indicator f) (-β) := by
  rw [arc, ← integral_indicator measurableSet_Ioc, Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with x
  rw [indicator_mul_right (Ioc a b) (fun t => phase (t * β)) f, smul_eq_mul]
  congr 1
  unfold phase
  push_cast
  congr 1
  ring

/-- Restricting the Fourier integral to the central arc only decreases its energy. -/
theorem arc_energy {a b Δ : ℝ} (hd : 0 < Δ) {f : ℝ → ℂ}
    (hi : IntegrableOn f (Ioc a b)) (hs : IntegrableOn (fun x => ‖f x‖^2) (Ioc a b)) :
    IntervalIntegrable (fun β => ‖arc a b f β‖^2) volume (-Δ) Δ ∧
    (∫ β in -Δ..Δ, ‖arc a b f β‖^2) ≤ (∫ x in Ioc a b, ‖f x‖^2) := by
  let g := (Ioc a b).indicator f
  have h1 : Integrable g := hi.integrable_indicator measurableSet_Ioc
  have he : (fun x => ‖g x‖^2) = (Ioc a b).indicator (fun x => ‖f x‖^2) := by
    ext x
    by_cases hx : x ∈ Ioc a b <;> simp [g, hx]
  have h2 : MemLp g 2 := by
    rw [memLp_two_iff_integrable_sq_norm h1.aestronglyMeasurable, he]
    exact hs.integrable_indicator measurableSet_Ioc
  obtain ⟨hF, hP⟩ := plancherel_L1_L2 g h1 h2
  have hI := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  simp only [arc_fourier]
  refine ⟨hI.comp_neg.intervalIntegrable, ?_⟩
  rw [intervalIntegral.integral_of_le (neg_le_self hd.le)]
  calc
    _ ≤ ∫ β, ‖𝓕 g (-β)‖^2 :=
      setIntegral_le_integral hI.comp_neg (Eventually.of_forall fun _ => sq_nonneg _)
    _ = ∫ x, ‖g x‖^2 := (integral_neg_eq_self (fun y => ‖𝓕 g y‖^2) volume).trans hP
    _ = _ := by rw [he, integral_indicator measurableSet_Ioc]

end
end GRHPillars.Sharp
