module

/- Adapted from GRHApplications.Circle, Representation, Mass and Arc (Apache-2.0)
   for all positive summands up to N. -/
public import GRHApex.PrefixGrid

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApex.Full
noncomputable section
open GRHPillars Finset
open scoped Classical
open GRHApplications (residues poly poly_cont poly_parseval primeWeight shiftedWeight coeff coeff_square
  phase_plus coeff_sum centre_totient inv_totient_bound residues_card log_scale)
open GRHApplications.Arc (log_bound scale)
open ArithmeticFunction

def block (N : ℕ) := Icc 1 N

def linearSum (N : ℕ) (β : ℝ) : ℂ := ∑ n ∈ block N, phase (n * β)

def model (N q a : ℕ) (α : ℝ) : ℂ := centre q a * linearSum N (α - (a:ℝ)/q)

def modelSquare (N : ℕ) (α : ℝ) : ℂ :=
  ∑ q ∈ Icc 1 (Nat.sqrt N), ∑ a ∈ residues q, model N q a α ^ 2

def modelMass (N : ℕ) (α : ℝ) : ℝ :=
  ∑ q ∈ Icc 1 (Nat.sqrt N), ∑ a ∈ residues q, ‖model N q a α‖ ^ 2

def primeSum (N : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ block N, (if n.Prime then (Real.log n : ℂ) else 0) * phase (n * α)

theorem model_eq_poly (N q a : ℕ) : model N q a = poly (block N) (shiftedWeight q a) := by
  funext x
  rw [model, linearSum, poly, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [shiftedWeight, mul_assoc, ← phase_plus, show (n:ℝ) * (x - a/q) =
    -(n:ℝ) * (a/q) + n*x by ring]

theorem model_cont (N q a : ℕ) : Continuous (model N q a) :=
  (model_eq_poly N q a).symm ▸ poly_cont (block N) (shiftedWeight q a)

theorem prime_cont (N : ℕ) : Continuous (primeSum N) := poly_cont (block N) primeWeight

theorem modelSquare_cont (N : ℕ) : Continuous (modelSquare N) :=
  continuous_finsetSum _ fun q _ => continuous_finsetSum _ fun a _ => (model_cont N q a).pow 2

theorem modelMass_cont (N : ℕ) : Continuous (modelMass N) :=
  continuous_finsetSum _ fun q _ => continuous_finsetSum _ fun a _ => (model_cont N q a).norm.pow 2

def pairMass (N m : ℕ) : ℝ :=
  ∑ i ∈ block N, ∑ j ∈ block N, if i+j = m then (1:ℝ) else 0

theorem coeff_model (N q a m : ℕ) :
    coeff (fun x => model N q a x ^ 2) m =
      (pairMass N m : ℂ) * (centre q a ^ 2 * phase (-(m:ℝ) * ((a:ℝ)/q))) := by
  rw [model_eq_poly, coeff_square, pairMass, Complex.ofReal_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  split
  · next he =>
      subst m
      rw [Complex.ofReal_one, one_mul, shiftedWeight, shiftedWeight, mul_mul_mul_comm,
        ← phase_plus, ← sq, Nat.cast_add, neg_add, add_mul]
  · simp

theorem coeff_modelSquare (N m : ℕ) :
    coeff (modelSquare N) m = (pairMass N m : ℂ) *
      ∑ q ∈ Icc 1 (Nat.sqrt N), ∑ a ∈ residues q,
        centre q a ^ 2 * phase (-(m:ℝ) * ((a:ℝ)/q)) := by
  unfold modelSquare
  rw [coeff_sum _ (fun q x => ∑ a ∈ residues q, model N q a x ^ 2)
    (fun q _ => continuous_finsetSum _ fun a _ => (model_cont N q a).pow 2), mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [coeff_sum _ (fun a x => model N q a x ^ 2) (fun a _ => (model_cont N q a).pow 2), mul_sum]
  exact sum_congr rfl fun a _ => coeff_model N q a m

def discrepancy (N : ℕ) (x : ℝ) : ℂ := modelSquare N x - primeSum N x ^ 2

theorem discrepancy_cont (N : ℕ) : Continuous (discrepancy N) :=
  (modelSquare_cont N).sub ((prime_cont N).pow 2)

theorem block_card {N : ℕ} (_hN : 1 ≤ N) : ((block N).card : ℝ) ≤ 6 * N := by
  rw [block, Nat.card_Icc, Nat.add_sub_cancel]
  linarith only [Nat.cast_nonneg (α := ℝ) N]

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
    exact Nat.mem_primesLE.mpr ⟨by have := (mem_Icc.mp hi).2; omega, h⟩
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
        (show (p:ℝ) ≤ 3 * (4*N) by linarith)).trans (log_bound hN))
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

def mangoldt (N : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ block N, (vonMangoldt n : ℂ) * phase (n * α)

/-- The model uses the same geometric sum as the grid, even when
the Dirichlet approximant lies outside the principal period. -/
theorem grid_identity (N r b : ℕ) (α : ℝ) (k : ℤ) :
    mangoldt N α - model N r b α =
      gridSum 1 N r b (α - (b:ℝ)/r - k) := by
  have h1 (n : ℕ) : phase (n * (α - (b:ℝ)/r - k)) = phase (n * (α - (b:ℝ)/r)) := by
    rw [mul_sub, show (n:ℝ)*k = ((↑n * k : ℤ) : ℝ) by push_cast; rfl, GRHApplications.Farey.phase_shift]
  have h2 (n : ℕ) : phase (n * ((b:ℝ)/r)) * phase (n * (α - (b:ℝ)/r)) = phase (n * α) := by
    rw [← phase_plus, ← mul_add, add_sub_cancel]
  rw [mangoldt, model, linearSum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  rw [h1, sub_mul, mul_assoc, h2]

/-- The omitted terms are supported on proper prime powers. -/
theorem powers {N : ℕ} (_hN : 1 ≤ N) (α : ℝ) :
    ‖primeSum N α - mangoldt N α‖ ≤
      Chebyshev.psi (6*N : ℕ) - Chebyshev.theta (6*N : ℕ) := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast,
    primeSum, mangoldt, ← sum_sub_distrib]
  have hs : block N ⊆ Ioc 0 (6*N) := by
    intro n hn
    exact mem_Ioc.mpr ⟨(mem_Icc.mp hn).1, by have := (mem_Icc.mp hn).2; omega⟩
  refine (norm_sum_le _ _).trans (le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter (fun n => ¬ n.Prime) hs) (fun _ _ _ => vonMangoldt_nonneg)))
  rw [sum_filter]
  refine sum_le_sum fun n _ => ?_
  by_cases hp : n.Prime
  · simp [hp, vonMangoldt_apply_prime]
  · simp [hp, Ar.norm_phase, abs_of_nonneg vonMangoldt_nonneg]

theorem power_error {N : ℕ} (hN : 16 ≤ N) (α : ℝ) :
    ‖primeSum N α - mangoldt N α‖^2 ≤
      384 * (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^4 := by
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hn' : 1 ≤ N := by omega
  have hl := log_scale hn'
  have hQ : (1:ℝ) ≤ Nat.sqrt N := by exact_mod_cast Nat.sqrt_pos.mpr hn'
  have h6 : (1:ℝ) ≤ (↑(6*N : ℕ) : ℝ) := by push_cast; linarith
  have hb := (powers hn' α).trans (Chebyshev.psi_sub_theta_le h6)
  push_cast at hb h6
  have hlo : Real.log (6 * (N:ℝ)) ≤ 2 * Real.log (3 * (N:ℝ)) :=
    (Real.log_le_log (by positivity) (show 6 * (N:ℝ) ≤ 3 * (4*N) by linarith)).trans
      (log_bound hN)
  calc
    _ ≤ (2 * Real.sqrt (6 * N) * Real.log (6 * N))^2 :=
      pow_le_pow_left₀ (norm_nonneg _) hb _
    _ = 24 * (N:ℝ) * Real.log (6 * N)^2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    _ ≤ 24 * (4 * (Nat.sqrt N : ℝ)^2) * (2 * Real.log (3 * (N:ℝ)))^2 := by
      have hs := scale hn'
      have hp := Real.log_nonneg h6
      gcongr
    _ = 384 * (Nat.sqrt N : ℝ)^2 * Real.log (3 * (N:ℝ))^2 := by ring
    _ ≤ _ := by gcongr <;> norm_num

end
end GRHApex.Full
