module

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmQuality

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

theorem scale_identity {n : ℕ} (hn : 0 < n) :
    growth 3 2 (1/(n:ℝ)) ^ n = 3^n / (9/4:ℝ)^(n+1) ∧
    ((6:ℝ) ^ (1+1/(n:ℝ))) ^ n = 6^(n+1) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hh : (1+1/(n:ℝ)) * n = ↑(n+1) := by push_cast; field_simp
  unfold growth base
  norm_num only [Nat.cast_ofNat, show ((3:ℝ)/2)^2 = 9/4 by norm_num]
  rw [div_pow, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 9/4),
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 6), hh, Real.rpow_natCast, Real.rpow_natCast]
  exact ⟨rfl,rfl⟩

theorem scale_test {n k t : ℕ} (hn : 0 < n) (hk : t ≤ k)
    (ha : (1:ℝ) < 3^n / (9/4:ℝ)^(n+1))
    (hb : (6:ℝ)^(n+1) ≤ (3^n / (9/4:ℝ)^(n+1))^t) :
    ¬ growth 3 2 (1/(n:ℝ)) ^ k < (6:ℝ) ^ (1+1/(n:ℝ)) := by
  intro hh
  have hp : 0 < growth 3 2 (1/(n:ℝ)) := by unfold growth base; positivity
  have hz := pow_lt_pow_left₀ hh (by positivity) hn.ne'
  obtain ⟨h1,h2⟩ := scale_identity hn
  rw [pow_right_comm, h1,h2] at hz
  exact hz.not_ge (hb.trans (pow_le_pow_right₀ ha.le hk))

theorem third_scale {k : ℕ} (hk : 138 ≤ k) :
    ¬ growth 3 2 (1/3) ^ k < (6:ℝ) ^ (1+1/3:ℝ) := by
  simpa using scale_test (n := 3) (by decide) hk (by norm_num) (by norm_num)

theorem tenth_scale {k : ℕ} (hk : 10 ≤ k) :
    ¬ growth 3 2 (1/10) ^ k < (6:ℝ) ^ (1+1/10:ℝ) := by
  simpa using scale_test (n := 10) (by decide) hk (by norm_num) (by norm_num)

end Iwm
