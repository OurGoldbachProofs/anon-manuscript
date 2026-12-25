module

public import GRHApplications.Representation
public import GRHApplications.ArcEnergy

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApplications
noncomputable section
open GRHPillars Finset

theorem block_card {N : ℕ} (hN : 1 ≤ N) : ((block N).card : ℝ) ≤ 6 * N := by
  rw [block, Nat.card_Icc]
  exact_mod_cast (show 6*N+1-N ≤ 6*N by omega)

theorem residues_card (q : ℕ) : (residues q).card = q.totient := by
  rw [residues, Nat.totient_eq_card_coprime]
  congr 1
  exact filter_congr fun _ _ => Nat.coprime_comm

theorem prime_mass {N : ℕ} (hN : 16 ≤ N) :
    (∫ x in (0:ℝ)..1, ‖primeSum N x‖^2) ≤
      48 * N * Real.log (3 * (N:ℝ)) := by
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
    _ ≤ ∑ p ∈ Nat.primesLE (6*N), 2 * L * Real.log (p:ℝ) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨h1,h2⟩ := Nat.mem_primesLE.mp hp
      have hp1 : (1:ℝ) ≤ p := by exact_mod_cast h2.pos
      have hp2 : (p:ℝ) ≤ 6 * N := by exact_mod_cast h1
      rw [sq]
      exact mul_le_mul_of_nonneg_right ((Real.log_le_log (by linarith)
        (show (p:ℝ) ≤ 3 * (4*N) by linarith)).trans (Arc.log_bound hN))
        (Real.log_nonneg hp1)
    _ ≤ 2 * L * (Real.log 4 * (↑(6*N : ℕ) : ℝ)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ht (by linarith)
    _ ≤ _ := by
      push_cast
      have h4 := Real.log_le_self (by norm_num : (0:ℝ) ≤ 4)
      calc
        _ ≤ 2 * L * (4 * (6 * N)) := by gcongr
        _ = _ := by unfold L; ring

theorem model_mass_row {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q) :
    (∫ x in (0:ℝ)..1, ∑ a ∈ residues q, ‖model N q a x‖^2) ≤
      6 * (N:ℝ) * (1 / (q.totient:ℝ)) := by
  have ht : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [intervalIntegral.integral_finsetSum (f := fun a x => ‖model N q a x‖^2)
    (fun a _ => ((model_cont N q a).norm.pow 2).intervalIntegrable _ _)]
  calc
    _ ≤ ∑ _a ∈ residues q, 6 * (N:ℝ) * (1 / (q.totient:ℝ))^2 := by
      refine sum_le_sum fun a ha => ?_
      rw [model_eq_poly, poly_parseval]
      simp only [shiftedWeight, norm_mul, Ar.norm_phase, mul_one, sum_const, nsmul_eq_mul]
      exact mul_le_mul (block_card hN)
        (pow_le_pow_left₀ (norm_nonneg _) (centre_totient hq (mem_filter.mp ha).2) _)
        (sq_nonneg _) (by positivity)
    _ = _ := by
      rw [sum_const, residues_card, nsmul_eq_mul]
      field_simp

theorem model_mass {N : ℕ} (hN : 1 ≤ N) :
    (∫ x in (0:ℝ)..1, modelMass N x) ≤ 48 * N * Real.log (3 * (N:ℝ)) := by
  let f := fun q x => ∑ a ∈ residues q, ‖model N q a x‖^2
  have hf (q) : Continuous (f q) :=
    continuous_finsetSum _ fun a _ => (model_cont N q a).norm.pow 2
  unfold modelMass
  rw [intervalIntegral.integral_finsetSum (f := f)
    (fun q _ => (hf q).intervalIntegrable _ _)]
  calc
    _ ≤ ∑ q ∈ Icc 1 (Nat.sqrt N), 6 * (N:ℝ) * (1 / (q.totient:ℝ)) :=
      sum_le_sum fun _ hq => model_mass_row hN (mem_Icc.mp hq).1
    _ ≤ 6 * (N:ℝ) * (8 * Real.log (3 * (N:ℝ))) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (inv_totient_bound (Nat.sqrt_pos.mpr hN) (Nat.sqrt_le_self N)) (by positivity)
    _ = _ := by ring

def totalMass (N : ℕ) (x : ℝ) : ℝ := ‖primeSum N x‖^2 + modelMass N x

theorem total_cont (N : ℕ) : Continuous (totalMass N) :=
  ((prime_cont N).norm.pow 2).add (modelMass_cont N)

theorem total_mass {N : ℕ} (hN : 16 ≤ N) :
    (∫ x in (0:ℝ)..1, totalMass N x) ≤ 96 * N * Real.log (3 * (N:ℝ)) := by
  unfold totalMass
  rw [intervalIntegral.integral_add (f := fun x => ‖primeSum N x‖^2)
    (((prime_cont N).norm.pow 2).intervalIntegrable _ _)
    ((modelMass_cont N).intervalIntegrable _ _)]
  linarith only [prime_mass hN, model_mass (show 1 ≤ N by omega)]

end
end GRHApplications
