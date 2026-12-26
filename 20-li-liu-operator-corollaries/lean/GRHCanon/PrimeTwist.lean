module

public import GRHCanon.PrimeAbel
public import GRHCanon.PrimeProjection

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHCanon.MV
noncomputable section
open Finset GRHPillars GRHApplications Real

variable {q N : ℕ}

theorem arc_cost {K n r β Q : ℝ} (hK : 4 ≤ K) (hn : K^6 ≤ n) (hr : 1 ≤ r)
    (hrn : r ≤ 4*n/K^2) (hQ : n/K^2 ≤ Q) (hb : |β| ≤ 1/(2*Q*r)) :
    √r * √n * (1 + 16*n*|β|) ≤ 10*n/K := by
  have k : 0 < K := by linarith
  have n0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have r0 : 0 < r := by linarith
  have q0 : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  have ht : K * √r ≤ 2 * √n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt n0.le,sq_sqrt r0.le]
    linarith only [(le_div_iff₀ (by positivity : 0 < K^2)).mp hrn]
  have hu : K^3 ≤ √n := (le_sqrt (by positivity) n0.le).mpr (by convert hn using 1; ring)
  have hv : K^3 ≤ √n * √r := hu.trans
    (le_mul_of_one_le_right (sqrt_nonneg _) (one_le_sqrt.mpr hr))
  have hβ : 16 * n * |β| ≤ 8 * K^2 / r := by
    refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 16*n)).trans ?_
    field_simp
    linarith only [(div_le_iff₀ (by positivity : 0 < K^2)).mp hQ]
  rw [mul_add,mul_one]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hβ (by positivity))).trans ?_
  have hr' := mul_self_sqrt r0.le
  have hn' := mul_self_sqrt n0.le
  have ha : √r * √n ≤ 2 * n / K := by
    rw [le_div_iff₀ k]
    linarith only [mul_le_mul_of_nonneg_right ht (sqrt_nonneg n),hn']
  have hc : √r * √n * (8 * K^2 / r) ≤ 8 * n / K := by
    rw [← mul_div_assoc, div_le_div_iff₀ r0 k]
    have hh := mul_le_mul_of_nonneg_left hv (show 0 ≤ √n * √r by positivity)
    rw [show √n * √r * (√n * √r) = n*r by rw [mul_mul_mul_comm,hn',hr']] at hh
    linarith only [hh]
  exact (add_le_add ha hc).trans_eq (by ring)

/-- Dirichlet approximation with a denominator strictly below the conductor.
The same cutoff pays for the projection and for the variation of the phase. -/
theorem prime_twist [NeZero q] (hg : PrimitiveGRH) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hN : N ≤ q) (α : ℝ)
    (hlarge : (10^19 * log (3 * (q:ℝ))^3)^6 ≤ (N:ℝ)) :
    ‖∑ p ∈ N.primesLE, χ p * phase (p * α)‖ ≤ (log (3 * (q:ℝ))^2)⁻¹ * N := by
  let L := log (3 * (q:ℝ))
  let K := 10^19 * L^3
  have hL : 1 ≤ L := log_scale (NeZero.pos q)
  have hl : 0 < L := by linarith
  have hK : 4 ≤ K := le_trans (by norm_num : (4:ℝ) ≤ 10^19 * 1^3) (by unfold K; gcongr)
  have hk : 0 < K := by linarith
  have hn : K^6 ≤ (N:ℝ) := hlarge
  have hn4 : 4 ≤ N := by
    have h : (4:ℝ) ≤ K^6 := le_trans (by norm_num : (4:ℝ) ≤ 4^6) (by gcongr)
    exact_mod_cast h.trans hn
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hx : 1 ≤ (N:ℝ) / K^2 := by
    rw [one_le_div (by positivity)]
    exact (pow_le_pow_right₀ (by linarith : 1 ≤ K) (by norm_num : 2 ≤ 6)).trans hn
  let Q := ⌈(N:ℝ)/K^2⌉₊
  have hQ : (N:ℝ)/K^2 ≤ Q := Nat.le_ceil _
  have hQ' : 1 ≤ Q := by exact_mod_cast hx.trans hQ
  obtain ⟨r,b,k,hr,hu,hb,hβ⟩ := Farey.approximate α hQ'
  let β := α - (b:ℝ)/r - k
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hrn : (r:ℝ) ≤ 4 * N / K^2 := by
    rw [mul_div_assoc]
    have h : (Q:ℝ) < (N:ℝ)/K^2+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hx,h,show (r:ℝ) ≤ 2 * Q by exact_mod_cast hu]
  have hrN : r < N := by
    have h : 4 * (N:ℝ) / K^2 < N := by
      rw [div_lt_iff₀ (by positivity), mul_comm (4:ℝ)]
      exact mul_lt_mul_of_pos_left (by nlinarith) hn0
    exact_mod_cast hrn.trans_lt h
  let : NeZero r := ⟨Nat.ne_of_gt hr⟩
  have hcost := arc_cost hK hn hr' hrn hQ hβ

  let f (p : ℕ) := χ p * phase (p * ((b:ℝ)/r))
  have he (p : ℕ) : χ p * phase (p * α) = f p * phase (p * β) := by
    unfold f β
    rw [mul_assoc,← phase_plus,← mul_add,show (b:ℝ)/r + (α - (b:ℝ)/r - k) = α-k by ring,
      mul_sub,show (p:ℝ)*k = ((↑p * k : ℤ) : ℝ) by push_cast; rfl,Farey.phase_shift]
  simp_rw [he]
  let B := 4 * 10^17 * L * (√r * √N)
  have hB (m : ℕ) (hm : m ≤ N) : ‖∑ p ∈ m.primesLE, f p‖ ≤ B := by
    refine (rational_prime hg hχ (hrN.trans_le hN) hm hN hn4 (mem_range.mp (mem_filter.mp hb).1)).trans ?_
    have ht : (r:ℝ) ≤ √r * √N := by
      simpa only [mul_self_sqrt (Nat.cast_nonneg r)] using
        mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Nat.cast_le.mpr hrN.le)) (sqrt_nonneg (r:ℝ))
    have hh := ht.trans (le_mul_of_one_le_left (by positivity) hL)
    unfold B L
    unfold L at hh
    linarith only [hh,Nat.cast_nonneg (α := ℝ) r]
  refine (perturb f β (by unfold B; positivity) hB).trans ?_
  unfold B
  rw [mul_assoc (4 * 10^17 * L)]
  refine (mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ 4 * 10^17 * L)).trans ?_
  change _ ≤ (L^2)⁻¹ * N
  unfold K
  field_simp
  linarith

end
end GRHCanon.MV
