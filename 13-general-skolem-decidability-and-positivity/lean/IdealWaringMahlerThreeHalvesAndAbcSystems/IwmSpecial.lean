module

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmGeneral
public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmScale

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

theorem max_obstruction {e M : ℝ} {k : ℕ} (abc : EffectiveAbcMax M e)
    (he : 0 < e) (bad : ¬ Good 3 2 k) :
    (2:ℝ)^k < M ∨ growth 3 2 e ^ k < (6:ℝ)^(1+e) := by
  have h := split_failure (u := 3) (v := 2) (K := 1) (M := M)
    (by decide) (by decide) (by decide) bad he (by
      intro a b c ht
      rw [one_mul]
      exact abc a b c ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2.1)
  rw [one_mul, rad_six] at h
  simpa only [Nat.cast_ofNat] using h

theorem sharp_tenth {M : ℝ} {k : ℕ} (abc : EffectiveAbcMax M (1/10))
    (bad : ¬ Good 3 2 k) : k ≤ 9 ∨ (2:ℝ)^k < M := by
  by_cases h : k ≤ 9
  · exact .inl h
  exact .inr ((max_obstruction abc (by norm_num) bad).resolve_right (tenth_scale (by omega)))

theorem third_obstruction {M : ℝ} {k : ℕ} (abc : EffectiveAbcMax M (1/3))
    (hk : 138 ≤ k) (bad : ¬ Good 3 2 k) : (2:ℝ)^k < M :=
  (max_obstruction abc (by norm_num) bad).resolve_right (third_scale hk)

end Iwm
