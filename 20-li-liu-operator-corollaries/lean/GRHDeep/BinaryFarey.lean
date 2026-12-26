module

/- Adapted from GRHApplications.FareyLinear, Farey and Arc (Apache-2.0).
   A first difference removes the quadratic weight before applying the
   chord bound. Farey spacing and the prime-power support are unchanged. -/
public import GRHDeep.BinaryWeight

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeep.Weighted
noncomputable section
open Finset GRHPillars GRHApplications

theorem weight_step {N n : ℕ} (hN : 1 ≤ N) (hn : n ∈ Ico N (6*N)) :
    |weight N n - weight N ↑(n+1 : ℕ)| ≤ 1 / (N:ℝ) := by
  have h : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (N:ℝ) ≤ n := by exact_mod_cast (mem_Ico.mp hn).1
  have h2 : (n:ℝ) + 1 ≤ 6 * N := by exact_mod_cast (mem_Ico.mp hn).2
  have e : weight N n - weight N ↑(n+1 : ℕ) =
      (2 * (n : ℝ) + 1 - 7 * N) / (10 * (N:ℝ)^2) := by
    unfold weight
    push_cast
    ring
  rw [e, abs_div, abs_of_pos (by positivity : 0 < 10 * (N:ℝ)^2)]
  have hb : |2 * (n : ℝ) + 1 - 7 * N| ≤ 10 * N := abs_le.mpr ⟨by linarith, by linarith⟩
  exact (div_le_div_of_nonneg_right hb (by positivity)).trans_eq (by field_simp)

theorem linear_shift (N : ℕ) (β : ℝ) (k : ℤ) : linearSum N (β - k) = linearSum N β := by
  refine sum_congr rfl fun n _ => ?_
  rw [mul_sub, show (n:ℝ)*k = ((↑n * k : ℤ) : ℝ) by push_cast; rfl, Farey.phase_shift]

/-- Both endpoint weights vanish, so only the first differences contribute. -/
theorem linear_difference (N : ℕ) (η : ℝ) :
    linearSum N η * (phase η - 1) =
      ∑ n ∈ Ico N (6*N), ((weight N n : ℂ) - weight N ↑(n+1 : ℕ)) *
        phase (↑(n+1 : ℕ) * η) := by
  let T (n : ℕ) := (weight N n : ℂ) * phase (n * η)
  have hle : N ≤ 6*N := by omega
  have hN : T N = 0 := by simp [T, weight]
  have h6 : T (6*N) = 0 := by simp [T, weight]
  have hl : linearSum N η = ∑ n ∈ Ico N (6*N), T n := by
    change (∑ n ∈ Icc N (6*N), T n) = _
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_succ_top hle, h6, add_zero]
  have ht := sum_Ico_sub T hle
  rw [h6, hN, sub_zero] at ht
  rw [hl, sum_mul, ← sub_zero (∑ n ∈ Ico N (6*N), T n * (phase η - 1)), ← ht,
    ← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  unfold T
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, phase_plus]
  ring

theorem linear_variation {N : ℕ} (hN : 1 ≤ N) (η : ℝ) :
    ‖linearSum N η * (phase η - 1)‖ ≤ 5 := by
  rw [linear_difference]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (1 / (N:ℝ)) ?_).trans_eq ?_)
  · intro n hn
    rw [norm_mul, Ar.norm_phase, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact weight_step hN hn
  rw [nsmul_eq_mul, Nat.card_Ico, show 6*N - N = 5*N by omega]
  push_cast
  have : (0:ℝ) < N := by exact_mod_cast hN
  field_simp

theorem norm_linear_bound {N : ℕ} (hN : 1 ≤ N) (q a : ℕ) (α : ℝ) {D : ℝ} (hD : 0 < D)
    (h : 1 / (2 * D) ≤ |Farey.displacement α q a|) :
    ‖linearSum N (α - (a:ℝ)/q)‖ ≤ 3 * D := by
  let η := Farey.displacement α q a
  have hc : 2 / D ≤ ‖phase η - 1‖ := by
    refine le_trans (b := 4 * |η|) ?_ (Farey.chord (abs_sub_round _))
    exact (show 2 / D = 4 * (1 / (2 * D)) by ring).trans_le
      (mul_le_mul_of_nonneg_left h (by norm_num))
  have hv := linear_variation hN η
  rw [norm_mul] at hv
  rw [← linear_shift N _ (round (α - (a:ℝ)/q))]
  change ‖linearSum N η‖ ≤ _
  have hh := (mul_le_mul_of_nonneg_left hc (norm_nonneg _)).trans hv
  rw [← mul_div_assoc, div_le_iff₀ hD] at hh
  linarith

open GRHApplications.Farey (displacement separated unique_near)

def remainder (N r b : ℕ) (α : ℝ) (q a : ℕ) : ℂ :=
  model N q a α ^ 2 - if q = r then (if a = b then model N q a α ^ 2 else 0) else 0

theorem sum_remainder {N r b : ℕ} (α : ℝ) (hr : 1 ≤ r) (hb : b ∈ residues r) :
    (∑ q ∈ Icc 1 (Nat.sqrt N), ∑ a ∈ residues q, remainder N r b α q a) =
      modelSquare N α - (if r ≤ Nat.sqrt N then model N r b α ^ 2 else 0) := by
  simp only [remainder, sum_sub_distrib, sum_ite_irrel, sum_ite_eq', sum_const_zero,
    mem_Icc, hr, true_and, hb, ↓reduceIte, modelSquare]

theorem norm_remainder {N r b q a : ℕ} {α D : ℝ} (hq : 1 ≤ q) (hu : q ≤ N)
    (ha : a ∈ residues q) (hD : 0 < D)
    (hf : ¬ (q = r ∧ a = b) → 1 / (2 * ((q:ℝ) * D)) ≤ |displacement α q a|) :
    ‖remainder N r b α q a‖ ≤ (24 * D * Real.log (3 * (N:ℝ))) ^ 2 := by
  by_cases he : q = r ∧ a = b
  · simp [remainder, he.1, he.2, sq_nonneg]
  have hn : 0 < (q:ℝ) := by exact_mod_cast hq
  have hlin := norm_linear_bound (hq.trans hu) q a α (by positivity) (hf he)
  have hr : remainder N r b α q a = model N q a α ^ 2 := by
    unfold remainder
    split_ifs <;> simp_all only [sub_zero, not_true_eq_false, and_self]
  rw [hr, norm_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [model, norm_mul]
  calc
    _ ≤ 8 * Real.log (3 * (N:ℝ)) / q * (3 * (q * D)) :=
      mul_le_mul (centre_bound hq hu (mem_filter.mp ha).2) hlin (norm_nonneg _)
        ((norm_nonneg _).trans (centre_bound hq hu (mem_filter.mp ha).2))
    _ = _ := by field_simp; ring

/-- At a fixed denominator all but at most one numerator enjoy the stronger
spacing bound. Each ordinary term costs only a logarithmic factor. -/
theorem row_bound {N Q r b q : ℕ} {α : ℝ} {v : ℤ} (hu : Q ≤ N) (hq : 1 ≤ q) (hqQ : q ≤ Q)
    (hr : r ≤ 2 * Q) (hb : b ∈ residues r)
    (hc : |α - (b:ℝ)/r - v| ≤ 1 / (2 * (Q:ℝ) * r)) :
    ‖∑ a ∈ residues q, remainder N r b α q a‖ ≤
      2880 * (Q:ℝ)^2 * Real.log (3 * (N:ℝ))^2 := by
  have hQ : (1:ℝ) ≤ Q := by exact_mod_cast hq.trans hqQ
  have hQ0 : (0:ℝ) < Q := zero_lt_one.trans_le hQ
  let close := fun a => |displacement α q a| < 1 / (2 * (q:ℝ))
  let f := fun a => ‖remainder N r b α q a‖
  have h₁ : (∑ a ∈ residues q with close a, f a) ≤
      (24 * (2 * (Q:ℝ)) * Real.log (3 * (N:ℝ))) ^ 2 := by
    refine (sum_le_card_nsmul _ f ((24 * (2 * (Q:ℝ)) * Real.log (3 * (N:ℝ))) ^ 2) ?_).trans ?_
    · intro a ha
      have ha' := (mem_filter.mp ha).1
      apply norm_remainder hq (hqQ.trans hu) ha' (by positivity)
      intro he
      rw [show 2 * ((q:ℝ) * (2 * Q)) = 4 * q * Q by ring]
      exact separated hqQ hr ha' hb he _ hc
    · rw [nsmul_eq_mul]
      exact mul_le_of_le_one_left (sq_nonneg _) (by rw [Nat.cast_le_one]; exact unique_near α q)
  have h₂ : (∑ a ∈ residues q with ¬close a, f a) ≤
      (Q:ℝ)^2 * (24 * 1 * Real.log (3 * (N:ℝ))) ^ 2 := by
    refine (sum_le_card_nsmul _ f ((24 * 1 * Real.log (3 * (N:ℝ))) ^ 2) ?_).trans ?_
    · intro a ha
      obtain ⟨ha, hn⟩ := mem_filter.mp ha
      apply norm_remainder hq (hqQ.trans hu) ha zero_lt_one
      intro _
      rw [mul_one]
      exact le_of_not_gt hn
    · have hl : (residues q).card ≤ q := (card_filter_le _ _).trans_eq (card_range q)
      have hm : ((residues q).filter fun a => ¬close a).card ≤ Q :=
        (card_filter_le _ _).trans (hl.trans hqQ)
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hm).trans (le_self_pow₀ hQ (by decide)))
        (sq_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  change (∑ a ∈ residues q, f a) ≤ _
  rw [← sum_filter_add_sum_filter_not _ close f]
  exact (add_le_add h₁ h₂).trans_eq (by ring)


/-- A single reduced Dirichlet approximant captures the large model term.
All other models together cost at most a constant times Q³ log²(3N), with
Q the integer square root of N. -/
theorem farey_model (N : ℕ) (hN : 16 ≤ N) (α : ℝ) :
    ∃ (r b : ℕ) (k : ℤ), 1 ≤ r ∧ r ≤ 2 * Nat.sqrt N ∧ b ∈ residues r ∧
      |α - (b:ℝ)/r - k| ≤ 1 / (2 * (Nat.sqrt N : ℝ) * r) ∧
      ‖modelSquare N α - (if r ≤ Nat.sqrt N then model N r b α ^ 2 else 0)‖ ≤
        10^8 * (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^2 := by
  have hQ := Nat.sqrt_pos.mpr (show 0 < N by omega)
  obtain ⟨r, b, k, hr, hu, hb, hc⟩ := Farey.approximate α hQ
  refine ⟨r, b, k, hr, hu, hb, hc, ?_⟩
  rw [← sum_remainder α hr hb]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _
    (fun q hq => row_bound (Nat.sqrt_le_self N)
      (mem_Icc.mp hq).1 (mem_Icc.mp hq).2 hu hb hc)).trans ?_)
  rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  calc
    _ = 2880 * (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^2 := by ring
    _ ≤ _ := by gcongr; norm_num

open ArithmeticFunction

/-- The omitted terms are supported on proper prime powers. -/
theorem powers {N : ℕ} (hN : 16 ≤ N) (α : ℝ) :
    ‖primeSum N α - mangoldt N α‖ ≤
      Chebyshev.psi (6*N : ℕ) - Chebyshev.theta (6*N : ℕ) := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast,
    primeSum, mangoldt, ← sum_sub_distrib]
  have hs : block N ⊆ Ioc 0 (6*N) := by
    intro n hn
    exact mem_Ioc.mpr ⟨lt_of_lt_of_le (by omega) (mem_Icc.mp hn).1, (mem_Icc.mp hn).2⟩
  refine (norm_sum_le _ _).trans (le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter (fun n => ¬ n.Prime) hs) (fun _ _ _ => vonMangoldt_nonneg)))
  rw [sum_filter]
  refine sum_le_sum fun n hn => ?_
  by_cases hp : n.Prime
  · simp [primeWeight, hp, vonMangoldt_apply_prime]
  · obtain ⟨hw, h1⟩ := weight_mem hN hn
    simp only [primeWeight, hp, not_false_eq_true, ↓reduceIte, mul_zero, zero_mul,
      zero_sub, norm_neg, norm_mul, Ar.norm_phase, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hw, abs_of_nonneg vonMangoldt_nonneg]
    exact mul_le_of_le_one_left vonMangoldt_nonneg h1

theorem power_error {N : ℕ} (hN : 16 ≤ N) (α : ℝ) :
    ‖primeSum N α - mangoldt N α‖^2 ≤
      384 * (Nat.sqrt N : ℝ)^2 * Real.log (3 * (N:ℝ))^2 := by
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hn' : 1 ≤ N := by omega
  have h6 : (1:ℝ) ≤ (↑(6*N : ℕ) : ℝ) := by push_cast; linarith
  have hb := (powers hN α).trans (Chebyshev.psi_sub_theta_le h6)
  push_cast at hb h6
  have hlo : Real.log (6 * (N:ℝ)) ≤ 2 * Real.log (3 * (N:ℝ)) :=
    (Real.log_le_log (by positivity) (show 6 * (N:ℝ) ≤ 3 * (4*N) by linarith)).trans
      (Arc.log_bound hN)
  calc
    _ ≤ (2 * Real.sqrt (6 * N) * Real.log (6 * N))^2 :=
      pow_le_pow_left₀ (norm_nonneg _) hb _
    _ = 24 * (N:ℝ) * Real.log (6 * N)^2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    _ ≤ 24 * (4 * (Nat.sqrt N : ℝ)^2) * (2 * Real.log (3 * (N:ℝ)))^2 := by
      have hs := Arc.scale hn'
      have hp := Real.log_nonneg h6
      gcongr
    _ = 384 * (Nat.sqrt N : ℝ)^2 * Real.log (3 * (N:ℝ))^2 := by ring

end
end GRHDeep.Weighted
