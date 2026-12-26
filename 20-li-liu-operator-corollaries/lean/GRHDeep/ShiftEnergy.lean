module

public import GRHDeep.LocalEnergy

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeep
noncomputable section
open GRHPillars MeasureTheory Set Filter
open scoped Classical

namespace Local
open Sharp
variable {a u : ℝ} {q : ℕ} [NeZero q]

def perronPrefix (a : ℝ) (χ : DirichletCharacter ℂ q) : ℝ → ℂ :=
  synth (line (4*a)) (spec (4*a) (B χ (4*a)))

lemma scale_log (ha : 4 ≤ a) : L (4*a) ≤ 2 * Real.log (3*a) := by
  unfold L
  have h := Real.log_le_log (by linarith : 0 < 3 * (4*a))
    (by nlinarith : 3 * (4*a) ≤ (3*a)^2)
  simpa only [Real.log_pow, Nat.cast_ofNat] using h

lemma prefix_cont (hg : PrimitiveGRH) (ha : 4 ≤ a) (χ : DirichletCharacter ℂ q) :
    ContinuousOn (perronPrefix a χ) (Ioi 0) :=
  Me.synth_cont _ (int_spec hg χ (by linarith : 8 ≤ 4*a))

lemma prefix_diff (hg : PrimitiveGRH) (ha : 4 ≤ a) (χ : DirichletCharacter ℂ q)
    {x : ℝ} (hx : a ≤ x) (hy : x ≤ 8*a) :
    ‖cumul (charCoeff χ) x - perronPrefix a χ x‖ ≤ 4 * Real.log (3*a) :=
  (sharp_error hg (by linarith : 8 ≤ 4*a) χ ⟨by linarith,by linarith⟩).trans
    (by linarith only [scale_log ha])

/-- The increment estimate for the continuous Perron approximation holds
down to arbitrarily small positive shifts. -/
lemma prefix_energy (hg : PrimitiveGRH) (ha : 4 ≤ a) (hq : (q:ℝ) ≤ 4*a)
    (χ : DirichletCharacter ℂ q) (hh : 0 < u) (hu : u ≤ a) :
    (∫ x in Ioc a (6*a), ‖perronPrefix a χ (x+u) - perronPrefix a χ x‖^2) ≤
    10^40 * Real.log (3*a)^2 * u * a := by
  let A := spec (4*a) (B χ (4*a))
  have hX : 8 ≤ 4*a := by linarith
  have h₁ : Integrable A := int_spec hg χ hX
  have h₂ : Continuous A := cont_spec hX (cont_B hg χ hX)
  have hd : Continuous (delta (4*a) A) :=
    h₂.sub (h₂.comp (continuous_id.add continuous_const))
  have hi := average_int hd (delta_int h₁ (4*a)) (4*a)
  have hl := zero_lt_one.trans_le (one_L hX)
  have he := remove_factor (prefix_cont hg ha χ)
    (fun _ hx => localize h₂ h₁ hx (4*a) (line (4*a))) hX hh (by linarith)
    hi (by positivity : 0 < 10^11 * L (4*a)) (localized_bound hg hX hq χ)
  rw [intervalIntegral.integral_of_le (by linarith), show 4*a/4 = a by ring,
    show 3*(4*a)/2 = 6*a by ring] at he
  have hp : 0 < a := by linarith
  refine he.trans ?_
  calc
    _ ≤ 10^16 * (10^11 * (2 * Real.log (3*a)))^2 * u * (4*a) := by
      gcongr
      exact scale_log ha
    _ ≤ _ := by linarith only [show 0 ≤ Real.log (3*a)^2 * u * a by positivity]

end Local
end
end GRHDeep
