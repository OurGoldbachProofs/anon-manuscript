module

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmCutoff
public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmScale

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

theorem multiplier_scale {H k : ℕ} (hk : 40*H + 138 ≤ k) :
    (2:ℝ)^H * 6^(1+1/3:ℝ) ≤ growth 3 2 (1/3) ^ k := by
  let B : ℝ := 3^3 / (9/4:ℝ)^(3+1:ℕ)
  have hp : 0 ≤ growth 3 2 (1/3) ^ k := by unfold growth base; positivity
  by_contra! h
  have hf := pow_lt_pow_left₀ h hp (by decide : (3:ℕ) ≠ 0)
  obtain ⟨h1,h2⟩ := scale_identity (n := 3) (by decide)
  simp only [Nat.cast_ofNat] at h1 h2
  rw [mul_pow, pow_right_comm (growth _ _ _), pow_right_comm (2:ℝ), h1,h2] at hf
  have h8 : (2:ℝ)^3 ≤ B^40 := by unfold B; norm_num
  have h6 : (6:ℝ)^(3+1:ℕ) ≤ B^138 := by unfold B; norm_num
  apply hf.not_ge
  calc
    _ ≤ (B^40)^H * B^138 := mul_le_mul (pow_le_pow_left₀ (by norm_num) h8 H) h6
      (by norm_num) (by positivity)
    _ = B^(40*H+138) := by rw [pow_add,pow_mul]
    _ ≤ B^k := pow_le_pow_right₀ (by unfold B; norm_num) hk

/-- Every failure past the given height supplies a primitive triple above the multiplier. -/
theorem multiplier_witness {H k : ℕ} (hk : 40*H + 138 ≤ k) (bad : ¬ Good 3 2 k) :
    ∃ a b c : ℕ, Triple a b c ∧ (2:ℝ)^H * (rad (a*b*c):ℝ)^(1+1/3:ℝ) < c := by
  by_contra! h
  have hh := split_failure (u := 3) (v := 2) (M := 0) (K := (2:ℝ)^H)
    (by decide) (by decide) (by decide) bad (by norm_num : (0:ℝ) < 1/3)
    (fun a b c ht => le_max_of_le_right (h a b c ht))
  rw [rad_six] at hh
  simp only [Nat.cast_ofNat] at hh
  exact (multiplier_scale hk).not_gt (hh.resolve_left (not_lt.mpr (by positivity)))

theorem third_multiplier_tail {H k : ℕ} (hk : 40*H + 138 ≤ k)
    (bound : ∀ a b c, Triple a b c → (c:ℝ) ≤ (2:ℝ)^H * (rad (a*b*c):ℝ)^(1+1/3:ℝ)) :
    Good 3 2 k := by
  by_contra bad
  obtain ⟨a,b,c,ht,hc⟩ := multiplier_witness hk bad
  exact hc.not_ge (bound a b c ht)

end Iwm
