import EffectiveCharacterSumsAndLinnik.SmoothThreshold
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveCharacterSumsAndLinnik

noncomputable def twistThree (m : ℕ) : ℝ :=
  if m % 3 = 0 then 0 else if m % 3 = 1 then 1 else -1

theorem sine_third (m : ℕ) :
    Real.sin (2*Real.pi*m/3) = Real.sqrt 3/2 * twistThree m := by
  have e : 2*Real.pi*m/3 = 2*Real.pi*(m%3:ℕ)/3 + (↑(m/3) : ℝ)*(2*Real.pi) := by
    have h : ((m%3:ℕ):ℝ)+3*↑(m/3:ℕ) = m := by exact_mod_cast Nat.mod_add_div m 3
    linear_combination -(2*Real.pi/3) * h
  rw [e, Real.sin_add_nat_mul_two_pi]
  unfold twistThree
  rcases (show m%3 = 0 ∨ m%3 = 1 ∨ m%3 = 2 by omega) with h|h|h
  · simp [h]
  · simp only [h, Nat.cast_one, mul_one, ite_true, one_ne_zero, ite_false]
    rw [show 2*Real.pi/3 = Real.pi-Real.pi/3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  · norm_num [h]
    rw [show 2*Real.pi*2/3 = 2*Real.pi-2*Real.pi/3 by ring, Real.sin_two_pi_sub,
      show 2*Real.pi/3 = Real.pi-Real.pi/3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

theorem cosine_half (m : ℕ) :
    1 - Real.cos (Real.pi*m) = if 2 ∣ m then 0 else 2 := by
  rw [mul_comm, Real.cos_nat_mul_pi]
  rcases Nat.even_or_odd m with h|h
  · simp [h.neg_one_pow, even_iff_two_dvd.mp h]
  · rw [h.neg_one_pow]
    have e : ¬2 ∣ m := by obtain ⟨k,h⟩ := h; omega
    norm_num [e]

theorem twisted_third (m : ℕ) :
    twistThree m * Real.sin (2*Real.pi*m/3) = if 3 ∣ m then 0 else Real.sqrt 3/2 := by
  simp only [sine_third, Nat.dvd_iff_mod_eq_zero]
  unfold twistThree
  split_ifs <;> ring

noncomputable def residualMass (N d : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 N, if d ∣ m then 0 else (m:ℝ)⁻¹

theorem harmonic_split (N d : ℕ) (hd : 0 < d) :
    residualMass N d = (harmonic N:ℝ) - (harmonic (N/d):ℝ) / d := by
  have e : (∑ m ∈ Finset.Icc 1 N with d ∣ m, (m:ℝ)⁻¹) =
      ∑ j ∈ Finset.Icc 1 (N/d), (j:ℝ)⁻¹ / d := by
    symm
    apply Finset.sum_bij' (fun j _ => j*d) (fun m _ => m/d)
    · intro j hj
      obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.mul_pos h1 hd,(Nat.le_div_iff_mul_le hd).mp h2⟩,dvd_mul_left _ _⟩
    · intro m hm
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hm
      obtain ⟨hu,hv⟩ := Finset.mem_Icc.mp h1
      exact Finset.mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hd).mpr
        (by simpa using Nat.le_of_dvd hu h2), Nat.div_le_div_right hv⟩
    · exact fun j _ => Nat.mul_div_cancel j hd
    · exact fun m hm => Nat.div_mul_cancel (Finset.mem_filter.mp hm).2
    · intro j _
      rw [Nat.cast_mul, mul_inv, div_eq_mul_inv]
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
    Finset.sum_div, ← e, Finset.sum_filter, ← Finset.sum_sub_distrib, residualMass]
  apply Finset.sum_congr rfl
  intro m _
  split <;> simp

theorem half_harmonic (N : ℕ) :
    (∑ m ∈ Finset.Icc 1 N, (1-Real.cos (Real.pi*m))/m) =
    2*((harmonic N:ℝ) - (harmonic (N/2):ℝ)/2) := by
  have u := harmonic_split N 2 (by decide)
  norm_num at u
  rw [← u, residualMass, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [cosine_half]
  split <;> simp [div_eq_mul_inv]

theorem third_harmonic (N : ℕ) :
    (∑ m ∈ Finset.Icc 1 N, twistThree m * Real.sin (2*Real.pi*m/3)/m) =
    Real.sqrt 3/2*((harmonic N:ℝ) - (harmonic (N/3):ℝ)/3) := by
  have u := harmonic_split N 3 (by decide)
  norm_num at u
  rw [← u, residualMass, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [twisted_third]
  split <;> simp [div_eq_mul_inv]

theorem parity_ratio : Real.sqrt 3 * ((Real.sqrt 3 / 2)*(1-1/3)) = 2*(1-1/2) := by
  linarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem residual_error {d n : ℕ} (hd : 1 ≤ d) (hn : d ≤ n) :
    |residualMass n d - (1-1/(d:ℝ))*Real.log n| ≤ 2 := by
  have hp : (0:ℝ)<d := by exact_mod_cast (show 0 < d from hd)
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0 < n from hd.trans hn)
  have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h2 : 1 ≤ n/d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hn)
  have a : Real.log n ≤ (harmonic n:ℝ) :=
    (Real.log_le_log hn0 (Nat.cast_le.mpr (Nat.le_succ n))).trans (log_add_one_le_harmonic n)
  have b := harmonic_le_one_add_log n
  have c : Real.log n - Real.log d ≤ (harmonic (n/d):ℝ) := by
    rw [← Real.log_div hn0.ne' hp.ne']
    apply le_trans _ (log_add_one_le_harmonic _)
    apply Real.log_le_log (div_pos hn0 hp)
    rw [div_le_iff₀ hp]
    exact_mod_cast (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (n/d)) |>.le
  have e : (harmonic (n/d):ℝ) ≤ 1 + Real.log n :=
    (harmonic_le_one_add_log _).trans (add_le_add_right (Real.log_le_log
      (Nat.cast_pos.mpr h2) (Nat.cast_le.mpr (Nat.div_le_self _ _))) _)
  rw [harmonic_split _ _ hd, abs_le]
  constructor <;> field_simp <;>
    linarith only [mul_le_mul_of_nonneg_left a hp.le, mul_le_mul_of_nonneg_left b hp.le,
      c,e,Real.log_le_self hp.le,h1]

theorem even_to_odd_error {n : ℕ} (hn : 3 ≤ n) :
    |Real.sqrt 3 * (Real.sqrt 3/2 * residualMass n 3) - 2 * residualMass n 2| ≤ 7 := by
  have h := residual_error (d := 3) (by decide) hn
  have g := residual_error (d := 2) (n := n) (by decide) (by omega)
  norm_num at h g
  have e : Real.sqrt 3 * (Real.sqrt 3/2 * residualMass n 3) =
      3/2 * residualMass n 3 := by
    linear_combination residualMass n 3 / 2 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  rw [e,abs_le]
  constructor <;> linarith only [(abs_le.mp h).1, (abs_le.mp h).2,
    (abs_le.mp g).1, (abs_le.mp g).2]

end EffectiveCharacterSumsAndLinnik
