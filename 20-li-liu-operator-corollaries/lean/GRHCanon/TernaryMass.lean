module

/- Adapts GRHApplications.Mass, TotientSum and GRHDeep.BinaryMass
   (Apache-2.0). The reciprocal totient sum ends at the square root.
   The square of the taper is bounded by 2/5. -/
public import GRHDeep.BinaryThree

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHCanon.Ternary
noncomputable section
open Finset GRHPillars GRHApplications
open GRHDeep.Weighted (tapered weight weight_mem)

theorem totient_bound {N : ℕ} (hn : 16 ≤ N) (hl : 82 ≤ Real.log (3 * (N:ℝ))) :
    (∑ j ∈ Icc 1 (Nat.sqrt N), 1 / (j.totient:ℝ)) ≤ 21/10 * Real.log (3 * (N:ℝ)) := by
  let Q := Nat.sqrt N
  have hq : 1 ≤ Q := Nat.sqrt_pos.mpr (by omega)
  have hp : (0:ℝ) < Q := by exact_mod_cast hq
  have hs : (Q:ℝ)^2 ≤ N := by exact_mod_cast Nat.le_sqrt'.mp le_rfl
  have he := Real.log_le_log (by positivity) (hs.trans (by linarith : (N:ℝ) ≤ 3*N))
  rw [Real.log_pow] at he
  push_cast at he
  have hh := harmonic_le_one_add_log Q
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] at hh
  simp only [Rat.cast_inv, Rat.cast_natCast] at hh
  have hb : (∑ j ∈ Icc 1 Q, (j:ℝ)⁻¹) ≤ 21/40 * Real.log (3*(N:ℝ)) := by
    linarith only [hh,hl,he]
  have hw := weighted_totient_sum Q (fun d => (d:ℝ)⁻¹) (by intro; positivity)
    (by intros; simp [mul_comm])
  refine le_trans (le_trans (sum_le_sum fun j hj => ?_) hw)
    ((mul_le_mul (inv_totient_weight_bound Q) hb
      (sum_nonneg fun _ _ => by positivity) (by norm_num)).trans_eq (by ring))
  have h : (0:ℝ) < j := by exact_mod_cast (mem_Icc.mp hj).1
  apply le_of_eq
  field_simp

theorem taper_mass {N : ℕ} (hN : 16 ≤ N) (w : ℕ → ℂ) :
    (∫ x in (0:ℝ)..1, ‖poly (block N) (tapered N w) x‖^2) ≤
      2/5 * ∫ x in (0:ℝ)..1, ‖poly (block N) w x‖^2 := by
  rw [poly_parseval, poly_parseval,mul_sum]
  refine sum_le_sum fun n hn => ?_
  have hn0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hu : weight N n ≤ 5/8 := by
    rw [weight,div_le_iff₀ (by positivity)]
    linarith only [sq_nonneg (2*(n:ℝ)-7*N)]
  rw [tapered, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (weight_mem hN hn).1 hu 2).trans (by norm_num)) (sq_nonneg _)

theorem prime_mass {N : ℕ} (hN : 16 ≤ N) (hL : 82 ≤ Real.log (3 * (N:ℝ))) :
    (∫ x in (0:ℝ)..1, ‖primeSum N x‖^2) ≤
      9 * N * Real.log (3 * (N:ℝ)) := by
  change (∫ x in (0:ℝ)..1, ‖poly (block N) primeWeight x‖^2) ≤ _
  rw [poly_parseval]
  let L := Real.log (3 * (N:ℝ))
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hl : 1 ≤ L := log_scale (by omega)
  have ht := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (6*N))
  rw [Chebyshev.theta_eq_sum_primesLE_log] at ht
  have hs : (block N).filter Nat.Prime ⊆ Nat.primesLE (6*N) := by
    intro p hp
    obtain ⟨hi, h⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨(mem_Icc.mp hi).2, h⟩
  calc
    _ = ∑ p ∈ (block N).filter Nat.Prime, Real.log (p:ℝ) ^ 2 := by
      rw [sum_filter]
      refine sum_congr rfl fun p _ => ?_
      unfold primeWeight
      split
      · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      · simp
    _ ≤ ∑ p ∈ Nat.primesLE (6*N), Real.log (p:ℝ)^2 :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)
    _ ≤ ∑ p ∈ Nat.primesLE (6*N), 21/20 * L * Real.log (p:ℝ) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨h1,h2⟩ := Nat.mem_primesLE.mp hp
      have hp1 : (1:ℝ) ≤ p := by exact_mod_cast h2.pos
      have hp2 : (p:ℝ) ≤ 6 * N := by exact_mod_cast h1
      rw [sq]
      have hu : Real.log (6*(N:ℝ)) ≤ 21/20 * L := by
        rw [show 6*(N:ℝ) = 2*(3*N) by ring, Real.log_mul (by norm_num) (by positivity)]
        unfold L
        linarith only [hL,Real.log_two_lt_d9]
      exact mul_le_mul_of_nonneg_right ((Real.log_le_log (by linarith) hp2).trans hu)
        (Real.log_nonneg hp1)
    _ ≤ 21/20 * L * (Real.log 4 * (↑(6*N : ℕ) : ℝ)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ht (by linarith)
    _ ≤ _ := by
      push_cast
      have h4 : Real.log 4 ≤ 7/5 := by
        rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
        push_cast
        linarith only [Real.log_two_lt_d9]
      calc
        _ ≤ 21/20 * L * (7/5 * (6 * N)) := by gcongr
        _ ≤ _ := by
          change _ ≤ 9 * (N:ℝ) * L
          linarith only [show 0 ≤ L*N by positivity]

theorem model_mass_row {N q : ℕ} (hN : 16 ≤ N) (hq : 1 ≤ q) :
    (∫ x in (0:ℝ)..1, ∑ a ∈ residues q, ‖GRHDeep.Weighted.model N q a x‖^2) ≤
      2/5 * (6 * (N:ℝ) * (1 / (q.totient:ℝ))) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (GRHApplications.model_mass_row (by omega : 1 ≤ N) hq) (by norm_num : (0:ℝ) ≤ 2/5))
  rw [intervalIntegral.integral_finsetSum
    (f := fun a x => ‖GRHDeep.Weighted.model N q a x‖^2)
    (fun a _ => ((GRHDeep.Weighted.model_cont N q a).norm.pow 2).intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (f := fun a x => ‖model N q a x‖^2)
    (fun a _ => ((model_cont N q a).norm.pow 2).intervalIntegrable _ _), mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [GRHDeep.Weighted.model_eq_poly, model_eq_poly]
  exact taper_mass hN _

theorem model_mass {N : ℕ} (hN : 16 ≤ N) (hL : 82 ≤ Real.log (3 * (N:ℝ))) :
    (∫ x in (0:ℝ)..1, GRHDeep.Weighted.modelMass N x) ≤ 26/5 * N * Real.log (3 * (N:ℝ)) := by
  let f := fun q x => ∑ a ∈ residues q, ‖GRHDeep.Weighted.model N q a x‖^2
  have hf (q) : Continuous (f q) :=
    continuous_finsetSum _ fun a _ => (GRHDeep.Weighted.model_cont N q a).norm.pow 2
  unfold GRHDeep.Weighted.modelMass
  rw [intervalIntegral.integral_finsetSum (f := f)
    (fun q _ => (hf q).intervalIntegrable _ _)]
  calc
    _ ≤ ∑ q ∈ Icc 1 (Nat.sqrt N), 2/5 * (6 * (N:ℝ) * (1 / (q.totient:ℝ))) :=
      sum_le_sum fun _ hq => model_mass_row hN (mem_Icc.mp hq).1
    _ ≤ 2/5 * (6 * (N:ℝ) * (21/10 * Real.log (3 * (N:ℝ)))) := by
      rw [← mul_sum,← mul_sum]
      gcongr
      exact totient_bound hN hL
    _ ≤ _ := by
      linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) N)
        (show 0 ≤ Real.log (3 * (N:ℝ)) by linarith)]

theorem total_mass {N : ℕ} (hN : 16 ≤ N) (hL : 82 ≤ Real.log (3 * (N:ℝ))) :
    (∫ x in (0:ℝ)..1, GRHDeep.Weighted.totalMass N x) ≤ 9 * N * Real.log (3 * (N:ℝ)) := by
  unfold GRHDeep.Weighted.totalMass
  rw [intervalIntegral.integral_add (f := fun x => ‖GRHDeep.Weighted.primeSum N x‖^2)
    (((GRHDeep.Weighted.prime_cont N).norm.pow 2).intervalIntegrable _ _)
    ((GRHDeep.Weighted.modelMass_cont N).intervalIntegrable _ _)]
  refine (add_le_add ((taper_mass hN primeWeight).trans
    (mul_le_mul_of_nonneg_left (prime_mass hN hL) (by norm_num))) (model_mass hN hL)).trans ?_
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) N)
    (show 0 ≤ Real.log (3 * (N:ℝ)) by linarith)]

end
end GRHCanon.Ternary
