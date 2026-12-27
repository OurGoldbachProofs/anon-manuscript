import Mathlib
import EffectiveDiscriminantsAndMalle.Interfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveDiscriminantsAndMalle.KernelPositivity

/-- The cosine is cut off at its first zeros. -/
noncomputable def wing (x : ℝ) : ℝ :=
  if |x| ≤ 1/2 then Real.cos (Real.pi*x) else 0

noncomputable def correlation (L x : ℝ) : ℝ :=
  2 * ∫ y : ℝ, wing y * wing (y+x/L)

noncomputable def damped (L x : ℝ) : ℝ :=
  correlation L x / Real.cosh (x/2)

noncomputable def spectrum (L t : ℝ) : ℝ :=
  2*L*(∫ y : ℝ, wing y * Real.cos (L*t*y))^2

/-- Real part of the shifted hyperbolic secant in the strip. -/
noncomputable def stripDensity (u t : ℝ) : ℝ :=
  Real.cos (Real.pi*u)*Real.cosh (Real.pi*t) /
    (Real.cos (Real.pi*u)^2 + Real.sinh (Real.pi*t)^2)

theorem cosine_sign {x : ℝ} (h : |x| ≤ 1/2) : 0 ≤ Real.cos (Real.pi*x) := by
  rcases abs_le.mp h with ⟨hl,hr⟩
  apply Real.cos_nonneg_of_mem_Icc
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl Real.pi_pos.le]
  · linarith only [mul_le_mul_of_nonneg_left hr Real.pi_pos.le]

theorem wing_nonneg (x : ℝ) : 0 ≤ wing x := by
  unfold wing
  split
  · exact cosine_sign (by assumption)
  · exact le_rfl

theorem corr_nonneg (L x : ℝ) : 0 ≤ correlation L x := by
  apply mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
  apply MeasureTheory.integral_nonneg
  exact fun y => mul_nonneg (wing_nonneg y) (wing_nonneg _)

theorem damped_nonneg (L x : ℝ) : 0 ≤ damped L x :=
  div_nonneg (corr_nonneg L x) (Real.cosh_pos _).le

theorem spectral_nonneg {L : ℝ} (h : 0 < L) (t : ℝ) : 0 ≤ spectrum L t := by
  unfold spectrum
  positivity

theorem density_nonneg {u : ℝ} (h : |u| < 1/2) (t : ℝ) : 0 ≤ stripDensity u t := by
  apply div_nonneg (mul_nonneg (cosine_sign h.le) (Real.cosh_pos _).le)
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem density_denominator (u t : ℝ) :
    (Real.cos u * Real.cosh t)^2 + (Real.sin u * Real.sinh t)^2 =
      Real.cos u ^ 2 + Real.sinh t ^ 2 := by
  rw [mul_pow, mul_pow, Real.cosh_sq, Real.sin_sq]
  ring

/-- Fourier identities used in the two versions of the formula. -/
def lineIdentity (L : ℝ) : Prop :=
  ∀ t, Interfaces.transform (correlation L) 0 t = spectrum L t

def stripIdentity (L : ℝ) : Prop :=
  ∀ u t : ℝ, |u| < 1/2 →
    MeasureTheory.Integrable (fun y => spectrum L y * stripDensity u (t-y)) ∧
    Interfaces.transform (damped L) u t =
      ∫ y : ℝ, spectrum L y * stripDensity u (t-y)

theorem prime_nonneg {F : ℝ → ℝ} (hf : ∀ x, 0 ≤ F x) (q k : ℕ) :
    0 ≤ Interfaces.primeTerm F q k :=
  div_nonneg (mul_nonneg (Real.log_natCast_nonneg q) (hf _)) (Real.sqrt_nonneg _)

theorem strip_nonneg {L : ℝ} (hl : 0 < L) (ht : stripIdentity L)
    (z : ℂ) (h : 0 < z.re ∧ z.re < 1) : 0 ≤ Interfaces.zeroTerm (damped L) z := by
  have hu : |z.re-1/2| < 1/2 := abs_lt.mpr (by constructor <;> linarith [h.1,h.2])
  unfold Interfaces.zeroTerm
  rw [(ht _ _ hu).2]
  apply MeasureTheory.integral_nonneg
  exact fun y => mul_nonneg (spectral_nonneg hl y) (density_nonneg hu _)

variable {K : Type} [Field K] [NumberField K] {F : ℝ → ℝ}

noncomputable def logRoot (K : Type) [Field K] [NumberField K] : ℝ :=
  Real.log |(NumberField.discr K : ℝ)| / Module.finrank ℚ K

noncomputable def score (K : Type) [Field K] [NumberField K] (F : ℝ → ℝ) : ℝ :=
  Interfaces.archMain F (Module.finrank ℚ K) (NumberField.InfinitePlace.nrRealPlaces K)
    - 2 * Interfaces.transform F (1/2) 0

theorem preserve_primes (P : Interfaces.PoitouWeil K F)
    (hz : ∀ i, 0 ≤ Interfaces.zeroTerm F (P.zeros i)) :
    score K F + 2*(∑ i ∈ P.places, Interfaces.primeTerm F (P.q i) (P.power i)) ≤
      Real.log |(NumberField.discr K : ℝ)| := by
  rw [P.formula]
  exact le_add_of_nonneg_right (tsum_nonneg hz)

theorem drop_primes (P : Interfaces.PoitouWeil K F)
    (hf : ∀ x, 0 ≤ F x) (hz : ∀ i, 0 ≤ Interfaces.zeroTerm F (P.zeros i)) :
    score K F / Module.finrank ℚ K ≤ logRoot K := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply le_trans _ (preserve_primes P hz)
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ => prime_nonneg hf _ _))

theorem unconditional {L : ℝ} (hl : 0 < L)
    (P : Interfaces.PoitouWeil K (damped L)) (ht : stripIdentity L) :
    score K (damped L) / Module.finrank ℚ K ≤ logRoot K := by
  apply drop_primes P (damped_nonneg L)
  intro i
  exact strip_nonneg hl ht _ ⟨(P.strip i).1, (P.strip i).2.1⟩

theorem on_line (erh : Interfaces.DedekindERH) {L : ℝ} (hl : 0 < L)
    (P : Interfaces.PoitouWeil K (correlation L)) (ht : lineIdentity L) (i : ℕ) :
    0 ≤ Interfaces.zeroTerm (correlation L) (P.zeros i) := by
  unfold Interfaces.zeroTerm
  rw [Interfaces.criticalOrdinate erh P, ht]
  exact spectral_nonneg hl _

theorem extended (erh : Interfaces.DedekindERH) {L : ℝ} (hl : 0 < L)
    (P : Interfaces.PoitouWeil K (correlation L)) (ht : lineIdentity L) :
    score K (correlation L) / Module.finrank ℚ K ≤ logRoot K :=
  drop_primes P (corr_nonneg L) (on_line erh hl P ht)

theorem mixed (erh : Interfaces.DedekindERH) {L M : ℝ} (hl : 0 < L) (hm : 0 < M)
    (P : Interfaces.PoitouWeil K (correlation L))
    (Q : Interfaces.PoitouWeil K (correlation M))
    (ht : lineIdentity L) (hu : lineIdentity M) (w : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    w*(score K (correlation L) +
      2*∑ i ∈ P.places, Interfaces.primeTerm (correlation L) (P.q i) (P.power i)) +
    (1-w)*(score K (correlation M) +
      2*∑ i ∈ Q.places, Interfaces.primeTerm (correlation M) (Q.q i) (Q.power i)) ≤
      Real.log |(NumberField.discr K : ℝ)| := by
  have ha := preserve_primes P (on_line erh hl P ht)
  have hb := preserve_primes Q (on_line erh hm Q hu)
  linarith only [mul_le_mul_of_nonneg_left ha hw,
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hw')]

end EffectiveDiscriminantsAndMalle.KernelPositivity

#print axioms EffectiveDiscriminantsAndMalle.KernelPositivity.cosine_sign
#print axioms EffectiveDiscriminantsAndMalle.KernelPositivity.wing_nonneg
#print axioms EffectiveDiscriminantsAndMalle.KernelPositivity.corr_nonneg
#print axioms EffectiveDiscriminantsAndMalle.KernelPositivity.damped_nonneg
#print axioms EffectiveDiscriminantsAndMalle.KernelPositivity.spectral_nonneg
#print axioms EffectiveDiscriminantsAndMalle.KernelPositivity.density_nonneg
#print axioms EffectiveDiscriminantsAndMalle.KernelPositivity.density_denominator
#print axioms EffectiveDiscriminantsAndMalle.KernelPositivity.prime_nonneg
#print axioms EffectiveDiscriminantsAndMalle.KernelPositivity.strip_nonneg
#print axioms EffectiveDiscriminantsAndMalle.KernelPositivity.preserve_primes
#print axioms EffectiveDiscriminantsAndMalle.KernelPositivity.drop_primes
#print axioms EffectiveDiscriminantsAndMalle.KernelPositivity.unconditional
#print axioms EffectiveDiscriminantsAndMalle.KernelPositivity.on_line
#print axioms EffectiveDiscriminantsAndMalle.KernelPositivity.extended
#print axioms EffectiveDiscriminantsAndMalle.KernelPositivity.mixed
#print axioms EffectiveDiscriminantsAndMalle.KernelPositivity.wing
#print axioms EffectiveDiscriminantsAndMalle.KernelPositivity.correlation
#print axioms EffectiveDiscriminantsAndMalle.KernelPositivity.damped
#print axioms EffectiveDiscriminantsAndMalle.KernelPositivity.spectrum
#print axioms EffectiveDiscriminantsAndMalle.KernelPositivity.stripDensity
#print axioms EffectiveDiscriminantsAndMalle.KernelPositivity.lineIdentity
#print axioms EffectiveDiscriminantsAndMalle.KernelPositivity.stripIdentity
#print axioms EffectiveDiscriminantsAndMalle.KernelPositivity.logRoot
#print axioms EffectiveDiscriminantsAndMalle.KernelPositivity.score
