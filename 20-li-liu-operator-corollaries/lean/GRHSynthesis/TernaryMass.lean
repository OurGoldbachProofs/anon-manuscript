module

/- Adapted from GRHApplications.TotientSum and Mass, GRHCanon.TernaryMass (Apache-2.0). -/
public import GRHCanon.TernaryMass

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesis.Ternary
noncomputable section
open Finset GRHPillars GRHApplications
open GRHDeep.Weighted (tapered weight weight_mem)
set_option maxHeartbeats 900000

lemma inv_weights (Q : ℕ) (hQ : 1 ≤ Q) :
    (∑ j ∈ Icc 1 Q, 1 / (j.totient:ℝ) * (j:ℝ)⁻¹) ≤ 957/400 := by
  let f := fun j : ℕ => ((j:ℝ)^2)⁻¹
  let F := fun j : ℕ => if j=1 then (33:ℝ)/20 else if j=2 then 13/20 else 2/(2*(j:ℝ)-1)
  let G := fun j : ℕ => if j=1 then (29:ℝ)/20 else if j=2 then 9/20 else 1/(2*(j:ℝ)-1)
  have ht (j : ℕ) (hj : 1 ≤ j) : f j ≤ -(F (j+1)) - -F j ∧
      1 / (j.totient:ℝ) * f j ≤ -(G (j+1)) - -G j := by
    by_cases h : j ≤ 2
    · interval_cases j <;> norm_num [f,F,G]
    have hj' : 2 < j := by omega
    have hjr : (2:ℝ) < j := by exact_mod_cast hj'
    have hφ : (2:ℝ) ≤ j.totient := by
      have := Nat.totient_pos.mpr hj
      obtain ⟨k,hk⟩ := Nat.totient_even hj'
      exact_mod_cast (show 2 ≤ j.totient by omega)
    have hh : (1:ℝ) / j.totient ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hφ
    have hp : (0:ℝ) < 2*j-1 := by linarith
    have hp' : (0:ℝ) < 2*((j:ℝ)+1)-1 := by linarith
    have hp'' : (0:ℝ) < j*2-1 := by linarith
    have hp₃ : (0:ℝ) < ((j:ℝ)+1)*2-1 := by linarith
    simp only [F,G,ite_eq_right (show j ≠ 1 by omega),ite_eq_right (show j ≠ 2 by omega),
      ite_eq_right (show j+1 ≠ 1 by omega),ite_eq_right (show j+1 ≠ 2 by omega),Nat.cast_add,Nat.cast_one]
    constructor
    · unfold f; field_simp; linarith
    · refine le_trans (mul_le_mul_of_nonneg_right hh (by unfold f; positivity : 0 ≤ f j)) ?_
      unfold f; field_simp; linarith
  have hqr : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hp : 0 < 2*((Q:ℝ)+1)-1 := by linarith
  have hb : ∑ j ∈ Icc 1 Q, f j ≤ 33/20 := by
    refine (sum_le_sum fun j hj => (ht j (mem_Icc.mp hj).1).1).trans ?_
    rw [sum_Icc_sub hQ (fun j => -(F j))]
    have h : 0 ≤ F (Q+1) := by unfold F; split_ifs <;> push_cast <;> positivity
    rw [show F 1 = 33/20 by simp [F]]
    linarith
  have hc : ∑ j ∈ Icc 1 Q, 1 / (j.totient:ℝ) * f j ≤ 29/20 := by
    refine (sum_le_sum fun j hj => (ht j (mem_Icc.mp hj).1).2).trans ?_
    rw [sum_Icc_sub hQ (fun j => -(G j))]
    have h : 0 ≤ G (Q+1) := by unfold G; split_ifs <;> push_cast <;> positivity
    rw [show G 1 = 29/20 by simp [G]]
    linarith
  have hw := weighted_totient_sum Q f (by intro; unfold f; positivity)
    (by intros; simp [f, mul_pow, mul_comm])
  refine le_trans (le_trans (sum_le_sum fun j hj => ?_) hw)
    ((mul_le_mul hc hb (sum_nonneg fun _ _ => by unfold f; positivity) (by norm_num)).trans_eq
      (by norm_num))
  have h : (0:ℝ) < j := by exact_mod_cast (mem_Icc.mp hj).1
  unfold f
  field_simp
  exact le_rfl

theorem discrete_moments {N : ℕ} (hN : 16 ≤ N) :
    ∑ n ∈ block N, weight N n ≤ 25/12 * (N:ℝ) ∧
    ∑ n ∈ block N, (weight N n)^2 ≤ 25/24 * (N:ℝ) := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let S₁ := fun x : ℝ => x*(x-1)/2
  let S₂ := fun x : ℝ => x*(x-1)*(2*x-1)/6
  let S₃ := fun x : ℝ => x^2*(x-1)^2/4
  let S₄ := fun x : ℝ => x*(x-1)*(2*x-1)*(3*x^2-3*x-1)/30
  let A := fun j : ℕ => (5*N*S₁ (j-N:ℝ)-S₂ (j-N:ℝ))/(10*(N:ℝ)^2)
  let B := fun j : ℕ => (25*(N:ℝ)^2*S₂ (j-N:ℝ)-10*N*S₃ (j-N:ℝ)+S₄ (j-N:ℝ))/(100*(N:ℝ)^4)
  have h : N ≤ 6*N := by omega
  constructor
  · refine le_trans (le_of_eq (b := ∑ j ∈ block N, (A (j+1) - A j)) ?_) ?_
    · apply sum_congr rfl
      intro j _
      unfold weight A S₁ S₂
      push_cast
      ring
    rw [block,sum_Icc_sub h]
    unfold A S₁ S₂
    push_cast
    field_simp
    linarith
  · refine le_trans (le_of_eq (b := ∑ j ∈ block N, (B (j+1) - B j)) ?_) ?_
    · apply sum_congr rfl
      intro j _
      unfold weight B S₂ S₃ S₄
      push_cast
      ring
    rw [block,sum_Icc_sub h]
    unfold B S₂ S₃ S₄
    push_cast
    field_simp
    linarith

theorem totient_bound {N : ℕ} (hn : 16 ≤ N) (hl : 72 ≤ Real.log (3 * (N:ℝ))) :
    (∑ j ∈ Icc 1 (Nat.sqrt N), 1 / (j.totient:ℝ)) ≤ 5/4 * Real.log (3 * (N:ℝ)) := by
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
  have hb : (∑ j ∈ Icc 1 Q, (j:ℝ)⁻¹) ≤ 13/25 * Real.log (3*(N:ℝ)) := by
    linarith only [hh,hl,he]
  have hw := weighted_totient_sum Q (fun d => (d:ℝ)⁻¹) (by intro; positivity)
    (by intros; simp [mul_comm])
  refine le_trans (le_trans (sum_le_sum fun j hj => ?_) hw)
    ((mul_le_mul (inv_weights Q hq) hb
      (sum_nonneg fun _ _ => by positivity) (by norm_num)).trans (by linarith only [hl]))
  have h : (0:ℝ) < j := by exact_mod_cast (mem_Icc.mp hj).1
  apply le_of_eq
  field_simp

theorem model_mass_row {N q : ℕ} (hN : 16 ≤ N) (hq : 1 ≤ q) :
    (∫ x in (0:ℝ)..1, ∑ a ∈ residues q, ‖GRHDeep.Weighted.model N q a x‖^2) ≤
      25/24 * (N:ℝ) * (1 / (q.totient:ℝ)) := by
  have ht : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [intervalIntegral.integral_finsetSum (f := fun a x => ‖GRHDeep.Weighted.model N q a x‖^2)
    (fun a _ => ((GRHDeep.Weighted.model_cont N q a).norm.pow 2).intervalIntegrable _ _)]
  calc
    _ ≤ ∑ _a ∈ residues q, 25/24 * (N:ℝ) * (1 / (q.totient:ℝ))^2 := by
      refine sum_le_sum fun a ha => ?_
      rw [GRHDeep.Weighted.model_eq_poly, poly_parseval]
      simp only [tapered, shiftedWeight, norm_mul, Ar.norm_phase, mul_one, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs, ← sum_mul]
      exact mul_le_mul (discrete_moments hN).2
        (pow_le_pow_left₀ (norm_nonneg _) (centre_totient hq (mem_filter.mp ha).2) _)
        (sq_nonneg _) (by positivity)
    _ = _ := by
      rw [sum_const, residues_card, nsmul_eq_mul]
      field_simp

theorem model_mass {N : ℕ} (hN : 16 ≤ N) (hL : 72 ≤ Real.log (3 * (N:ℝ))) :
    (∫ x in (0:ℝ)..1, GRHDeep.Weighted.modelMass N x) ≤ 131/100 * N * Real.log (3 * (N:ℝ)) := by
  let f := fun q x => ∑ a ∈ residues q, ‖GRHDeep.Weighted.model N q a x‖^2
  have hf (q) : Continuous (f q) :=
    continuous_finsetSum _ fun a _ => (GRHDeep.Weighted.model_cont N q a).norm.pow 2
  unfold GRHDeep.Weighted.modelMass
  rw [intervalIntegral.integral_finsetSum (f := f)
    (fun q _ => (hf q).intervalIntegrable _ _)]
  calc
    _ ≤ ∑ q ∈ Icc 1 (Nat.sqrt N), 25/24 * (N:ℝ) * (1 / (q.totient:ℝ)) :=
      sum_le_sum fun _ hq => model_mass_row hN (mem_Icc.mp hq).1
    _ ≤ 25/24 * (N:ℝ) * (5/4 * Real.log (3 * (N:ℝ))) := by
      rw [← mul_sum]
      gcongr
      exact totient_bound hN hL
    _ ≤ _ := by
      linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) N)
        (show 0 ≤ Real.log (3 * (N:ℝ)) by linarith)]

end
end GRHSynthesis.Ternary
