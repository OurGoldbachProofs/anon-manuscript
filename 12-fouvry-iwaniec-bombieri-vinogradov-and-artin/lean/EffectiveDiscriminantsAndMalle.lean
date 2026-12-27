import Mathlib
import EffectiveDiscriminantsAndMalle.CubicClosures
import EffectiveDiscriminantsAndMalle.GeometryComparison
import EffectiveDiscriminantsAndMalle.Interfaces
import EffectiveDiscriminantsAndMalle.KernelPositivity
import EffectiveDiscriminantsAndMalle.KummerCount
import EffectiveDiscriminantsAndMalle.KummerSieve
import EffectiveDiscriminantsAndMalle.PermutationOrbits
import EffectiveDiscriminantsAndMalle.PrimeCycles
import EffectiveDiscriminantsAndMalle.QuadraticClassification
import EffectiveDiscriminantsAndMalle.QuadraticRegulators
import EffectiveDiscriminantsAndMalle.Rabinowitsch
import EffectiveDiscriminantsAndMalle.ReducedForms
import EffectiveDiscriminantsAndMalle.RelativeLimits
import EffectiveDiscriminantsAndMalle.SexticGrowth
import EffectiveDiscriminantsAndMalle.ZeroMajorant

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveDiscriminantsAndMalle

/-- External analytic data, needed only beyond the finite table.
The Euler estimate is at two, before moving to one. -/
def imaginaryInput (d h : ℕ) : Prop :=
  Interfaces.DedekindERH → 1400 < d →
    ∃ (ell J : ℝ) (D : ZeroMajorant.HadamardData 1 (Real.log d) ell),
      J-ZeroMajorant.gammaJet D.zetaThree ≤ 1.52058 ∧
      -J ≤ ZeroMajorant.jet D.e₀ D.e₁ D.e₂ D.e₃ ∧
      Real.log (Real.pi*h) = ell + Real.log d/2

theorem beyondTable {d h : ℕ} (rh : Interfaces.DedekindERH) (data : imaginaryInput d h)
    (hd : 1400 < d) : 2 < h := by
  obtain ⟨ell,J,D,ha,he,hc⟩ := data rh hd
  exact ZeroMajorant.quadratic_tail d h
    (ZeroMajorant.imaginary_bound d h ell J D ha he hc) (by omega)

theorem imaginaryList (K : Type) [Field K] [NumberField K] (rh : Interfaces.DedekindERH)
    (hn : NumberField.discr K < 0)
    (hf : ReducedForms.fundamental (NumberField.discr K).natAbs)
    (hg : Nonempty (ClassGroup (NumberField.RingOfIntegers K) ≃
      QuadraticClassification.Forms (NumberField.discr K).natAbs))
    (data : imaginaryInput (NumberField.discr K).natAbs (NumberField.classNumber K)) :
    (NumberField.classNumber K = 1 ↔ NumberField.discr K ∈
      QuadraticClassification.negative ReducedForms.one) ∧
    (NumberField.classNumber K = 2 ↔ NumberField.discr K ∈
      QuadraticClassification.negative ReducedForms.two) ∧
    (NumberField.discr K ∉ QuadraticClassification.negative ReducedForms.one →
      NumberField.discr K ∉ QuadraticClassification.negative ReducedForms.two →
      3 ≤ NumberField.classNumber K) :=
  QuadraticClassification.signed_classification K hn hf hg (beyondTable rh data)

theorem exactCutoffs {d h : ℕ} (hf : ReducedForms.fundamental d)
    (hg : h = Nat.card (QuadraticClassification.Forms d)) (rh : Interfaces.DedekindERH)
    (data : imaginaryInput d h) :
    (h = 1 → d ≤ 163) ∧ (h ≤ 2 → d ≤ 427) :=
  QuadraticClassification.ceilings d h hf hg (beyondTable rh data)

theorem rootBounds {K : Type} [Field K] [NumberField K]
    {L M : ℝ} (hl : 0 < L) (hm : 0 < M)
    (A : Interfaces.PoitouWeil K (KernelPositivity.damped L))
    (B : Interfaces.PoitouWeil K (KernelPositivity.correlation M))
    (ht : KernelPositivity.stripIdentity L) (hs : KernelPositivity.lineIdentity M)
    (rh : Interfaces.DedekindERH) :
    Real.exp (max (KernelPositivity.score K (KernelPositivity.damped L) / Module.finrank ℚ K)
      (KernelPositivity.score K (KernelPositivity.correlation M) / Module.finrank ℚ K)) ≤
        Real.exp (KernelPositivity.logRoot K) :=
  Real.exp_le_exp.mpr (max_le (KernelPositivity.unconditional hl A ht)
    (KernelPositivity.extended rh hm B hs))

theorem logExcess {A B : Type} (w : Interfaces.KummerBoxes A B) (T : ℝ) :
    ∀ᶠ x in Filter.atTop, T * SexticGrowth.scale x < (w.bounded x).card := by
  let x₀ := ((16000 * (w.base:ℝ)^4)^2)^2
  filter_upwards [Filter.eventually_ge_atTop x₀,
    Filter.eventually_ge_atTop (Real.exp (24576000*T+1))] with x hx he
  have hp := (Real.exp_pos _).trans_le he
  have hlog := Real.log_le_log (Real.exp_pos _) he
  rw [Real.log_exp] at hlog
  have hg := mul_lt_mul_of_pos_left (show 24576000*T < Real.log x by linarith)
    (Real.sqrt_pos_of_pos hp)
  rw [SexticGrowth.originalScale]
  linarith only [hg, KummerCount.effectiveLower w hx]

end EffectiveDiscriminantsAndMalle

#print axioms EffectiveDiscriminantsAndMalle.beyondTable
#print axioms EffectiveDiscriminantsAndMalle.imaginaryList
#print axioms EffectiveDiscriminantsAndMalle.exactCutoffs
#print axioms EffectiveDiscriminantsAndMalle.rootBounds
#print axioms EffectiveDiscriminantsAndMalle.logExcess
#print axioms EffectiveDiscriminantsAndMalle.imaginaryInput
