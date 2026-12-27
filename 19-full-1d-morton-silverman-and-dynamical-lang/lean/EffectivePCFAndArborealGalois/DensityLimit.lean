import Mathlib
import EffectivePCFAndArborealGalois.OrbitPrimeRate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectivePCFAndArborealGalois.DensityLimit

export EffectivePCFAndArborealGalois.OrbitPrimeRate (countPrimes orbitCount RationalCount TowerSlice rate)
export EffectivePCFAndArborealGalois.ArborealInterfaces (DedekindERH Chebotarev)
export EffectivePCFAndArborealGalois.DepthChoice (depth)

noncomputable def rationalFrobenius (S : Set Unit) (X : ℝ) : ℕ := by
  classical
  exact if () ∈ S then countPrimes X else 0

theorem rational_case (erh : DedekindERH) (input : Chebotarev 0 rationalFrobenius) :
    RationalCount := by
  intro X hX
  have h := input.estimate erh Set.univ (fun _ _ _ => trivial) X hX
  simpa [rationalFrobenius] using h

noncomputable def density (f : ℤ → ℤ) (z : ℤ) (X : ℝ) :=
  (orbitCount f z X : ℝ) / countPrimes X

variable {C : ℝ} {I : ℕ} {f : ℤ → ℤ} {z : ℤ}

theorem explicit_rate (erh : DedekindERH) (base : Chebotarev 0 rationalFrobenius)
    (hC : 1 ≤ C) (tower : ∀ n, TowerSlice f z n C I)
    {X : ℝ} (hX : Real.exp 256 ≤ X) :
    density f z X ≤ (4*C + 4*I*(2+C)) / Real.log (Real.log X) := by
  have ht : 256 ≤ Real.log X := (Real.le_log_iff_exp_le
    ((Real.exp_pos _).trans_le hX)).mpr hX
  have h := rate erh (rational_case erh base) hC ht (tower (depth (Real.log X)))
  rw [Real.exp_log ((Real.exp_pos _).trans_le hX)] at h
  exact h

theorem density_zero (erh : DedekindERH) (base : Chebotarev 0 rationalFrobenius)
    (hC : 1 ≤ C) (tower : ∀ n, TowerSlice f z n C I) :
    Filter.Tendsto (density f z) Filter.atTop (nhds 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds
    ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).const_div_atTop
      (4*C + 4*I*(2+C)))
  · exact Filter.Eventually.of_forall (fun X => by unfold density; positivity)
  · filter_upwards [Filter.eventually_ge_atTop (Real.exp 256)] with X hX
    exact explicit_rate erh base hC tower hX

end EffectivePCFAndArborealGalois.DensityLimit

#print axioms EffectivePCFAndArborealGalois.DensityLimit.rational_case
#print axioms EffectivePCFAndArborealGalois.DensityLimit.explicit_rate
#print axioms EffectivePCFAndArborealGalois.DensityLimit.density_zero
