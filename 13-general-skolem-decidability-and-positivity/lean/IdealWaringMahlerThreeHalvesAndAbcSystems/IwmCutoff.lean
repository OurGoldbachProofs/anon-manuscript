module

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmQuality

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

noncomputable def cut (B K : ℝ) : ℕ := ⌈Real.log K / Real.log B⌉₊

theorem power_cut {B K : ℝ} {k : ℕ} (hB : 1 < B) (h : B^k < K) : k < cut B K := by
  have hb : 0 < B := by linarith
  have hp := Real.log_lt_log (by positivity) h
  rw [Real.log_pow] at hp
  exact Nat.lt_ceil.mpr ((lt_div_iff₀ (Real.log_pos hB)).mpr hp)

theorem remove_divisor {D R F H : ℝ} (hd : 1 ≤ D) (hr : 0 < R) (hf : 0 ≤ F)
    (h : D/R*F < H) : F < H * R := by
  rw [div_mul_eq_mul_div, div_lt_iff₀ hr] at h
  exact lt_of_le_of_lt (le_mul_of_one_le_left hf hd) h

theorem split_failure {u v k : ℕ} {e M K : ℝ} (hv : 1 < v) (hu : v < u)
    (h : u.Coprime v) (bad : ¬ Good u v k) (he : 0 < e)
    (bound : ∀ a b c, Triple a b c →
      (c:ℝ) ≤ max M (K*(rad (a*b*c):ℝ)^(1+e))) :
    (v:ℝ)^k < M ∨ growth u v e ^ k < K * (rad (u*v):ℝ)^(1+e) := by
  have hv' : 0 < v := by omega
  obtain ⟨hd,a,b,c,ht,hc,hr⟩ := failure_quality hv' hu h bad he
  rcases le_max_iff.mp (bound a b c ht) with h1|h2
  · exact .inl (hc.trans_le h1)
  right
  have ha : 0 < (rad (a*b*c):ℝ) := by exact_mod_cast Nat.radical_pos _
  have hb : 0 < (rad (u*v):ℝ) := by exact_mod_cast Nat.radical_pos _
  have hg : 0 < growth u v e := by
    have := base_pos hv' hu
    have := hv'.trans hu
    unfold growth
    positivity
  exact remove_divisor (Real.one_le_rpow hd (by linarith)) (by positivity) (by positivity)
    (hr.trans_le ((div_le_iff₀ (by positivity)).mpr h2))

end Iwm
