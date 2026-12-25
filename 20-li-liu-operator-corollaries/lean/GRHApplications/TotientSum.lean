module

/-
Copyright (c) 2026 kehangzhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
The divisor inequality is adapted from TotientReciprocalTailKit.
Here a single weighted estimate treats both reciprocal exponents.
-/
public import GRHApplications.Circle

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApplications
noncomputable section
open Finset

/-- `d / φ d ≤ ∑_{j ∣ d} 1 / φ j`, from `∑_{k ∣ d} φ k = d` and `φ k * φ (d / k) ≤ φ d`. -/
theorem div_totient_le_sum_inv_totient (d : ℕ) (hd : 0 < d) :
    (d : ℝ) / (Nat.totient d : ℝ) ≤ ∑ j ∈ d.divisors, (1 : ℝ) / (Nat.totient j : ℝ) := by
  have hφ : (0 : ℝ) < Nat.totient d := by exact_mod_cast Nat.totient_pos.mpr hd
  have hsum : (d : ℝ) = ∑ k ∈ d.divisors, (Nat.totient k : ℝ) := by
    exact_mod_cast (Nat.sum_totient d).symm
  rw [hsum, Finset.sum_div, ← Nat.sum_div_divisors d (fun j => (1:ℝ) / (Nat.totient j : ℝ))]
  apply Finset.sum_le_sum
  intro k hk
  have hkd : k ∣ d := Nat.dvd_of_mem_divisors hk
  have hk0 : 0 < k := Nat.pos_of_mem_divisors hk
  have hq0 : 0 < d / k := Nat.div_pos (Nat.le_of_dvd hd hkd) hk0
  have hφq : (0:ℝ) < Nat.totient (d / k) := by exact_mod_cast Nat.totient_pos.mpr hq0
  have hsup : Nat.totient k * Nat.totient (d / k) ≤ Nat.totient d := by
    have := Nat.totient_super_multiplicative k (d / k)
    rwa [Nat.mul_div_cancel' hkd] at this
  have hsupR : (Nat.totient k : ℝ) * (Nat.totient (d / k) : ℝ) ≤ (Nat.totient d : ℝ) := by
    exact_mod_cast hsup
  rw [div_le_div_iff₀ hφ hφq]
  linarith

theorem weighted_totient_sum (Q : ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (hm : ∀ a b, f (a*b) = f a * f b) :
    ∑ d ∈ Icc 1 Q, (d:ℝ) / d.totient * f d ≤
      (∑ j ∈ Icc 1 Q, 1 / (j.totient:ℝ) * f j) * ∑ m ∈ Icc 1 Q, f m := by
  calc
    _ ≤ ∑ d ∈ Icc 1 Q, ∑ j ∈ d.divisors, 1 / (j.totient:ℝ) * f d := by
      refine sum_le_sum fun d hd => ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (div_totient_le_sum_inv_totient d
        (mem_Icc.mp hd).1) (hf _)
    _ = ∑ j ∈ Icc 1 Q, ∑ d ∈ Icc 1 Q with j ∣ d, 1 / (j.totient:ℝ) * f d := by
      apply sum_comm'
      intro d j
      constructor
      · rintro ⟨hd, hj⟩
        have h := Nat.dvd_of_mem_divisors hj
        have h' := mem_Icc.mp hd
        exact ⟨mem_filter.mpr ⟨hd,h⟩, mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hj,
          (Nat.le_of_dvd h'.1 h).trans h'.2⟩⟩
      · rintro ⟨hd,_⟩
        obtain ⟨hd, hj⟩ := mem_filter.mp hd
        exact ⟨hd, Nat.mem_divisors.mpr ⟨hj, Nat.ne_of_gt (mem_Icc.mp hd).1⟩⟩
    _ ≤ _ := by
      rw [sum_mul]
      refine sum_le_sum fun j hj => ?_
      have hj' : 0 < j := (mem_Icc.mp hj).1
      have hs : (Icc 1 Q).filter (fun d => j ∣ d) ⊆ (Icc 1 Q).image (j * ·) := by
        intro d hd
        obtain ⟨hd, m, rfl⟩ := mem_filter.mp hd
        have hu := mem_Icc.mp hd
        refine mem_image.mpr ⟨m, mem_Icc.mpr ⟨?_, (Nat.le_mul_of_pos_left m hj').trans hu.2⟩, rfl⟩
        exact Nat.pos_of_ne_zero fun e => by simp [e] at hu
      refine (sum_le_sum_of_subset_of_nonneg hs (fun d _ _ =>
        mul_nonneg (by positivity) (hf d))).trans ?_
      rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hj' h), mul_sum]
      exact sum_le_sum fun m _ => by rw [hm, mul_assoc]

theorem inv_totient_weight_bound (Q : ℕ) :
    (∑ j ∈ Icc 1 Q, 1 / (j.totient:ℝ) * (j:ℝ)⁻¹) ≤ 4 := by
  let f := fun j : ℕ => ((j:ℝ)^2)⁻¹
  have hb : ∑ j ∈ Icc 1 Q, f j ≤ 2 := by
    rw [show Icc 1 Q = Ioo 0 (Q+1) by ext; simp only [mem_Icc, mem_Ioo]; omega]
    simpa [f] using sum_Ioo_inv_sq_le (α := ℝ) 0 (Q+1)
  have hc : ∑ j ∈ Icc 1 Q, 1 / (j.totient:ℝ) * f j ≤ 2 := by
    refine le_trans (sum_le_sum fun j hj => ?_) hb
    have ht : (1:ℝ) ≤ j.totient := by exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp hj).1
    exact mul_le_of_le_one_left (by unfold f; positivity) ((div_le_one (by linarith)).mpr ht)
  have hw := weighted_totient_sum Q f (by intro; unfold f; positivity)
    (by intros; simp [f, mul_pow, mul_comm])
  refine le_trans (le_trans (sum_le_sum fun j hj => ?_) hw)
    ((mul_le_mul hc hb (sum_nonneg fun _ _ => by unfold f; positivity) (by norm_num)).trans_eq
      (by norm_num))
  have h : (0:ℝ) < j := by exact_mod_cast (mem_Icc.mp hj).1
  unfold f
  field_simp
  exact le_rfl

theorem log_scale {N : ℕ} (hn : 1 ≤ N) : 1 ≤ Real.log (3 * (N:ℝ)) := by
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  exact le_trans (by linarith [Real.log_three_gt_d9] : 1 ≤ Real.log 3)
    (Real.log_le_log (by norm_num) (by linarith))

theorem harmonic_block_bound {Q N : ℕ} (hq : 1 ≤ Q) (hu : Q ≤ N) :
    (∑ q ∈ Icc 1 Q, (q:ℝ)⁻¹) ≤ 2 * Real.log (3 * (N:ℝ)) := by
  have hh := harmonic_le_one_add_log Q
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] at hh
  simp only [Rat.cast_inv, Rat.cast_natCast] at hh
  have hp : (0:ℝ) < Q := by exact_mod_cast hq
  have hu' : (Q:ℝ) ≤ N := by exact_mod_cast hu
  linarith only [hh, log_scale (hq.trans hu),
    Real.log_le_log hp (show (Q:ℝ) ≤ 3 * N by linarith)]

theorem inv_totient_bound {Q N : ℕ} (hq : 1 ≤ Q) (hu : Q ≤ N) :
    (∑ j ∈ Icc 1 Q, 1 / (j.totient:ℝ)) ≤ 8 * Real.log (3 * (N:ℝ)) := by
  have hw := weighted_totient_sum Q (fun d => (d:ℝ)⁻¹) (by intro; positivity)
    (by intros; simp [mul_comm])
  refine le_trans (le_trans (sum_le_sum fun j hj => ?_) hw)
    ((mul_le_mul (inv_totient_weight_bound Q) (harmonic_block_bound hq hu)
      (sum_nonneg fun _ _ => by positivity) (by norm_num)).trans_eq (by ring))
  have h : (0:ℝ) < j := by exact_mod_cast (mem_Icc.mp hj).1
  apply le_of_eq
  field_simp

end
end GRHApplications
