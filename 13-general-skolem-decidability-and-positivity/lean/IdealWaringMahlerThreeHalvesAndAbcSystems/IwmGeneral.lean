module

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmBoundary
public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmCutoff
public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

theorem rational_max {u v k : ℕ} {M e : ℝ} (hv : 1 < v) (hu : v < u) (h : u.Coprime v)
    (he : 0 < e) (hg : 1 < growth u v e) (abc : EffectiveAbcMax M e)
    (hk : max (cut v M) (cut (growth u v e) ((rad (u*v):ℝ)^(1+e))) ≤ k) :
    Good u v k := by
  by_contra bad
  have hh := split_failure (M := M) (K := 1) hv hu h bad he (by
    intro a b c ht
    rw [one_mul]
    exact abc a b c ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2.1)
  rw [one_mul] at hh
  rcases hh with hlo | hhi
  · exact (power_cut (by exact_mod_cast hv) hlo).not_ge (max_le_iff.mp hk).1
  · exact (power_cut hg hhi).not_ge (max_le_iff.mp hk).2

theorem rational_multiplier {u v k : ℕ} {K e : ℝ} (hv : 1 < v) (hu : v < u)
    (h : u.Coprime v) (he : 0 < e) (hg : 1 < growth u v e) (abc : EffectiveAbc K e)
    (hk : cut (growth u v e) (K * (rad (u*v):ℝ)^(1+e)) ≤ k) : Good u v k := by
  by_contra bad
  have hh := split_failure (M := 0) (K := K) hv hu h bad he (by
    intro a b c ht
    exact le_max_of_le_right (abc a b c ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2.1))
  exact (power_cut hg (hh.resolve_left (not_lt.mpr (by positivity)))).not_ge hk

theorem rational_uniform {u v k : ℕ} (hv : 1 < v) (hu : v < u) (hl : u < v^2)
    (h : u.Coprime v) (abc : TheoremA)
    (hk : let e := epsilon u v
          max (cut v (tow 6 (10^15 * (1+⌈1/e⌉₊))))
            (cut (growth u v e) ((rad (u*v):ℝ)^(1+e))) ≤ k) : Good u v k :=
  rational_max hv hu h (positive_margin hv hu hl).1 (positive_margin hv hu hl).2
    (abc _ (positive_margin hv hu hl).1) hk

end Iwm
