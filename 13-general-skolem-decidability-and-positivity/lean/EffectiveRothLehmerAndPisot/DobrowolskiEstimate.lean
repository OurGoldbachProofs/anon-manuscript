module
public import EffectiveRothLehmerAndPisot.DobrowolskiPowers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveRothLehmerAndPisot
noncomputable section
open Polynomial Finset Matrix Real

lemma dob_log_size {d k : ℝ} (hd : 3 ≤ d) (hk : 256 ≤ k) (hl : 128 * log d ≤ k * log k) :
    log ((k + k^2) * d) ≤ k * log k / 32 := by
  have hk' : 0 < k := by linarith
  have hd' : 0 < d := by linarith
  have hx : k + k^2 ≤ k^3 := by
    nlinarith only [hk, mul_nonneg (show 0 ≤ k-2 by linarith) (sq_nonneg k)]
  rw [Real.log_mul (by positivity) hd'.ne']
  have h := Real.log_le_log (by positivity) hx
  rw [Real.log_pow] at h
  norm_num at h
  have hlk := Real.log_nonneg (by linarith : 1 ≤ k)
  linarith [mul_le_mul_of_nonneg_right hk hlk]

lemma dob_prime_cost {k : ℕ} {S : Finset ℕ} (hk : 256 ≤ k) (hs : S.card = k^2)
    (hx : ∀ p ∈ S, (p : ℝ) ≤ 257 * (k : ℝ)^2 * log k) :
    (k : ℝ) + ∑ p : S, (p.1 : ℝ) ≤ 258 * (k : ℝ)^4 * log k := by
  have hk' : 256 ≤ (k : ℝ) := by exact_mod_cast hk
  have hl : 1 ≤ log (k : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hs' := sum_le_sum (s := (univ : Finset S)) fun p _ => hx p.val p.property
  rw [sum_const, card_univ, Fintype.card_coe, hs, nsmul_eq_mul] at hs'
  push_cast at hs'
  have h4 : (k : ℝ) ≤ (k : ℝ)^4 := by exact_mod_cast Nat.le_self_pow (by decide : 4 ≠ 0) k
  linarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (k : ℝ)^4)]

lemma dob_cost {d k P M : ℝ} (hd : 3 ≤ d) (hk : 256 ≤ k) (hl : 128 * log d ≤ k * log k)
    (hp : P ≤ 258 * k^4 * log k) (hm : 0 ≤ M)
    (h : d * k^3 * log k ≤
      2 * ((((k + k^2) * d) + 2 * d * k^2) * log ((k + k^2) * d) +
        ((k + k^2) * d) * (P * M))) :
    1 ≤ 2048 * k^3 * M := by
  have hk' : 0 < k := by linarith
  have hd' : 0 < d := by linarith
  have hlk : 0 < log k := Real.log_pos (by linarith)
  have hN : (k + k^2) * d ≤ 2 * d * k^2 := by
    rw [show 2 * d * k ^ 2 = (2 * k ^ 2) * d by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hk]) hd'.le
  have h1 : (((k + k^2) * d) + 2 * d * k^2) * log ((k + k^2) * d) ≤
      (2 * d * k^2 + 2 * d * k^2) * (k * log k / 32) :=
    mul_le_mul_of_nonneg_left (dob_log_size hd hk hl) (by positivity) |>.trans
      (mul_le_mul_of_nonneg_right (add_le_add_left hN _) (by positivity))
  have h2 : ((k + k^2) * d) * (P * M) ≤ (2 * d * k^2) * (258 * k^4 * log k * M) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp hm) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hN (by positivity))
  apply (mul_le_mul_iff_right₀ (show 0 < d * k^3 * log k by positivity)).mp
  linarith only [h, h1, h2, show 0 ≤ d * k^6 * log k * M by positivity]

lemma dob_simplify {d k M : ℝ} (hd : 3 ≤ d) (hk : 256 ≤ k)
    (hu : k * log (log d) ≤ 257 * log d) (h : 1 ≤ 2048 * k^3 * M) :
    1 / (2048 * (257 : ℝ)^3) * (log (log d) / log d)^3 ≤ M := by
  have hld : 1 < log d := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hl : 0 < log (log d) := Real.log_pos hld
  have hk' : 0 < k := by linarith
  have hld' : 0 < log d := by linarith
  have hr : log (log d) / log d ≤ 257 / k :=
    (div_le_div_iff₀ hld' hk').mpr (by linarith)
  calc
    _ ≤ 1 / (2048 * (257 : ℝ)^3) * (257 / k)^3 := by gcongr
    _ = 1 / (2048 * k^3) := by field_simp
    _ ≤ M := (div_le_iff₀ (by positivity)).mpr (by linarith)

variable {K : Type*} [Field K] [Algebra ℚ K] [CharZero K] [FiniteDimensional ℚ K] [IsGalois ℚ K]

theorem dob_lower_orbit {d : ℕ} (a : DobRoots K d) (e : K →ₐ[ℚ] ℂ) (hd : 3 ≤ d) :
    1 / (2048 * (257 : ℝ)^3) * (log (log d) / log d)^3 ≤ dobMass a e := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨k, hk, hu, hl⟩ := dob_parameter hd
  have : NeZero k := ⟨by omega⟩
  obtain ⟨S, hs, hp⟩ := dob_choose a hk hl
  have h := dob_raw a e hs (fun p h => (hp p h).1) (fun p h => (hp p h).2.1)
    (fun p h => (hp p h).2.2.2)
  have hcost := dob_prime_cost hk hs (fun p h => (hp p h).2.2.1)
  have hd' : 3 ≤ (d : ℝ) := by exact_mod_cast hd
  have hk' : 256 ≤ (k : ℝ) := by exact_mod_cast hk
  have hm := dob_mass_nonneg a e
  exact dob_simplify hd' hk' hu (dob_cost hd' hk' hl hcost hm h)

#print axioms dob_log_size
#print axioms dob_prime_cost
#print axioms dob_cost
#print axioms dob_simplify
#print axioms dob_lower_orbit

end
end EffectiveRothLehmerAndPisot
