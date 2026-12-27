import ExplicitLValuesAndPrimeBiases.CantelliLimits
import ExplicitLValuesAndPrimeBiases.CriticalDivisors
import ExplicitLValuesAndPrimeBiases.OrbitBias
import ExplicitLValuesAndPrimeBiases.ResidueEnvelope
import ExplicitLValuesAndPrimeBiases.SpectralMass
import ExplicitLValuesAndPrimeBiases.FejerWindows
import ExplicitLValuesAndPrimeBiases.CosineGaps
import ExplicitLValuesAndPrimeBiases.ShiftedEstimates

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExplicitLValuesAndPrimeBiases

theorem positivePrimeWindow {ι : Type} (s : Finset ι) (x c : ι → ℝ)
    (T L D main zeros trivial ram powers : ℝ) (ht : 1 ≤ T) (hd : 0 ≤ D)
    (hl : 100000 * (1 + D) ≤ L)
    (eq : (∑ i ∈ s, c i * CosineGaps.weight (x i)) =
      main - zeros - trivial - ram - powers)
    (hm : 93 / 200 * T * L ≤ main)
    (hz : |zeros| ≤ 371 / 200 * (D / 2 + T * (2 + L / 4) + 2) + 9 * T)
    (hp : |trivial| + |ram| + |powers| ≤ 1) :
    ∃ i ∈ s, |x i| < 1 :=
  CosineGaps.witness s x c (CosineGaps.removePowers _ _ _ _ _ _ _ eq hz hp
    ((CosineGaps.threshold T L D ht hd hl).trans_le hm))

theorem raceLowerBound (p first second : ℝ → ℝ) (m v B k : ℝ)
    (hm : 0 < m) (hv : 0 ≤ v) (hk : 0 < k) (hb : v ≤ B) (hs : k * B ≤ m ^ 2)
    (h₁ : Filter.Tendsto first Filter.atTop (nhds m))
    (h₂ : Filter.Tendsto second Filter.atTop (nhds (m ^ 2 + v)))
    (hp : ∀ᶠ y in Filter.atTop, p y ≤ 1)
    (he : ∀ b : ℝ, 0 ≤ b → ∀ᶠ y in Filter.atTop,
      2 * b * first y - b ^ 2 * second y ≤ p y) :
    k / (k + 1) ≤ Filter.liminf p Filter.atTop :=
  (CantelliLimits.threshold m v k hm hv hk
    ((mul_le_mul_of_nonneg_left hb hk.le).trans hs)).trans
    (CantelliLimits.logarithmicLimit p first second m v hm hv h₁ h₂ hp he)

theorem rootAverage {ι : Type} (s : Finset ι) (d q : ι → ℝ)
    (hd : ∀ i ∈ s, 0 < d i) (D g b k : ℝ) (hg : 1 < g)
    (hdim : ∑ i ∈ s, d i ^ 2 = g - 1) (hcond : ∑ i ∈ s, d i * q i = D)
    (hx : ∀ i ∈ s, 0 < b + q i / d i)
    (hu : ∀ i ∈ s, 0 < k + 2 * Real.log (b + q i / d i))
    (ha : 0 < b + D / (g - 1)) (hv : 0 < k + 2 * Real.log (b + D / (g - 1))) :
    (∑ i ∈ s, d i ^ 2 * Real.log (k + 2 * Real.log (b + q i / d i))) ≤
      (g - 1) * Real.log (k + 2 * Real.log (b + D / (g - 1))) := by
  have he := ResidueEnvelope.conductorMean s d q hd D g b hg hdim hcond
  have h := ResidueEnvelope.jensenResidue s (fun i => d i ^ 2) (fun i => b + q i / d i)
    k _ (fun i _ => sq_nonneg _) hx hu ha hv he
  rw [hdim] at h
  exact h

theorem analyticOrder {ι : Type} (s : Finset ι) (x : ι → ℝ)
    (C G P g p poles L : ℝ) (hL : 0 < L)
    (atCentre : ∀ i ∈ s, x i = 0)
    (S : ℝ) (hm : ∑ i ∈ s, FejerWindows.kernel (x i) ≤ S)
    (h : L * S = C + g - 2 * p + poles) (hg : g ≤ G) (hp : -P ≤ p) :
    (s.card : ℝ) ≤ (C + G + 2 * P + poles) / L :=
  (FejerWindows.multiplicity s x S atCentre hm).trans
    (FejerWindows.zeroBudget _ _ _ _ _ _ hL h _ _ hg hp)

end ExplicitLValuesAndPrimeBiases
