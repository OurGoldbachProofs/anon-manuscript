module

/- Adapted from GRHDeep.BinaryWeight, BinaryMass, BinaryGrid and BinaryFarey
   (Apache-2.0). The flat part contains every summand of interest. -/
public import GRHApex.FlatGrid
public import GRHApex.UnweightedGoldbach

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApex.Flat
noncomputable section
open GRHPillars Finset
open GRHApplications (residues poly poly_cont primeWeight shiftedWeight coeff coeff_square
  phase_plus coeff_sum centre_totient inv_totient_bound residues_card log_scale poly_parseval)
open GRHApplications.Arc (log_bound)
open GRHDeep.Weighted (addWeight)
open scoped Classical

def linearSum (N : ℕ) (β : ℝ) : ℂ := ∑ n ∈ support N, (weight N n : ℂ) * phase (n * β)

def model (N q a : ℕ) (α : ℝ) : ℂ := centre q a * linearSum N (α - (a:ℝ)/q)

def modelSquare (N : ℕ) (α : ℝ) : ℂ :=
  ∑ q ∈ Icc 1 (Nat.sqrt N), ∑ a ∈ residues q, model N q a α ^ 2

def modelMass (N : ℕ) (α : ℝ) : ℝ :=
  ∑ q ∈ Icc 1 (Nat.sqrt N), ∑ a ∈ residues q, ‖model N q a α‖ ^ 2

def primeSum (N : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ support N, (weight N n : ℂ) * primeWeight n * phase (n * α)

def mangoldt (N : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ support N, (weight N n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) * phase (n * α)

def totalMass (N : ℕ) (x : ℝ) : ℝ := ‖primeSum N x‖^2 + modelMass N x

def discrepancy (N : ℕ) (x : ℝ) : ℂ := modelSquare N x - primeSum N x ^ 2

def tapered (N : ℕ) (w : ℕ → ℂ) (n : ℕ) : ℂ := (weight N n : ℂ) * w n

theorem model_eq_poly (N q a : ℕ) :
    model N q a = poly (support N) (tapered N (shiftedWeight q a)) := by
  funext x
  rw [model, linearSum, poly, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [tapered, shiftedWeight, show (n:ℝ) * (x - a/q) =
    -(n:ℝ) * (a/q) + n*x by ring, phase_plus]
  ring

theorem model_cont (N q a : ℕ) : Continuous (model N q a) :=
  (model_eq_poly N q a).symm ▸ poly_cont (support N) (tapered N (shiftedWeight q a))

theorem prime_cont (N : ℕ) : Continuous (primeSum N) :=
  poly_cont (support N) (tapered N primeWeight)

theorem modelSquare_cont (N : ℕ) : Continuous (modelSquare N) :=
  continuous_finsetSum _ fun q _ => continuous_finsetSum _ fun a _ => (model_cont N q a).pow 2

theorem modelMass_cont (N : ℕ) : Continuous (modelMass N) :=
  continuous_finsetSum _ fun q _ => continuous_finsetSum _ fun a _ => (model_cont N q a).norm.pow 2

theorem discrepancy_cont (N : ℕ) : Continuous (discrepancy N) :=
  (modelSquare_cont N).sub ((prime_cont N).pow 2)

theorem total_cont (N : ℕ) : Continuous (totalMass N) :=
  ((prime_cont N).norm.pow 2).add (modelMass_cont N)

/-- Tapering coefficients by factors in [0,1] is contractive for the L² norm. -/
theorem poly_mass {N : ℕ} (hN : 16 ≤ N) (w : ℕ → ℂ) :
    (∫ x in (0:ℝ)..1, ‖poly (support N) (tapered N w) x‖^2) ≤
      ∫ x in (0:ℝ)..1, ‖poly (support N) w x‖^2 := by
  rw [poly_parseval, poly_parseval]
  refine sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  obtain ⟨hl,hu⟩ := weight_mem (by omega : 1 ≤ N) n
  rw [tapered, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl]
  exact mul_le_of_le_one_left (norm_nonneg _) hu

theorem prime_mass {N : ℕ} (hN : 16 ≤ N) :
    (∫ x in (0:ℝ)..1, ‖primeSum N x‖^2) ≤ 192 * N * Real.log (3 * (N:ℝ)) := by
  have hh := Full.prime_mass (show 16 ≤ 2*N by omega)
  refine (poly_mass hN primeWeight).trans (hh.trans ?_)
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hlog := (Real.log_le_log (show 0 < 3*(2*(N:ℝ)) by positivity)
    (show 3*(2*(N:ℝ)) ≤ 3*(4*N) by linarith)).trans (log_bound hN)
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) N)]

theorem support_card (N : ℕ) : ((support N).card : ℝ) ≤ 6 * N := by
  rw [support, Nat.card_Icc, Nat.add_sub_cancel]
  push_cast
  linarith only [Nat.cast_nonneg (α := ℝ) N]

theorem model_mass_row {N q : ℕ} (hN : 16 ≤ N) (hq : 1 ≤ q) :
    (∫ x in (0:ℝ)..1, ∑ a ∈ residues q, ‖model N q a x‖^2) ≤
      6 * (N:ℝ) * (1 / (q.totient:ℝ)) := by
  have ht : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [intervalIntegral.integral_finsetSum (f := fun a x => ‖model N q a x‖^2)
    (fun a _ => ((model_cont N q a).norm.pow 2).intervalIntegrable _ _)]
  calc
    _ ≤ ∑ _a ∈ residues q, 6 * (N:ℝ) * (1 / (q.totient:ℝ))^2 := by
      refine sum_le_sum fun a ha => ?_
      rw [model_eq_poly]
      refine (poly_mass hN _).trans ?_
      rw [poly_parseval]
      simp only [shiftedWeight, norm_mul, Ar.norm_phase, mul_one, sum_const, nsmul_eq_mul]
      exact mul_le_mul (support_card N)
        (pow_le_pow_left₀ (norm_nonneg _) (centre_totient hq (mem_filter.mp ha).2) _)
        (sq_nonneg _) (by positivity)
    _ = _ := by
      rw [sum_const, residues_card, nsmul_eq_mul]
      field_simp

theorem model_mass {N : ℕ} (hN : 16 ≤ N) :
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
        (inv_totient_bound (Nat.sqrt_pos.mpr (by omega)) (Nat.sqrt_le_self N)) (by positivity)
    _ = _ := by ring

theorem total_mass {N : ℕ} (hN : 16 ≤ N) :
    (∫ x in (0:ℝ)..1, totalMass N x) ≤ 240 * N * Real.log (3 * (N:ℝ)) := by
  unfold totalMass
  rw [intervalIntegral.integral_add (f := fun x => ‖primeSum N x‖^2)
    (((prime_cont N).norm.pow 2).intervalIntegrable _ _)
    ((modelMass_cont N).intervalIntegrable _ _)]
  linarith only [prime_mass hN, model_mass hN]

open ArithmeticFunction

/-- The omitted terms are supported on proper prime powers. -/
theorem powers {N : ℕ} (hN : 16 ≤ N) (α : ℝ) :
    ‖primeSum N α - mangoldt N α‖ ≤
      Chebyshev.psi (6*N : ℕ) - Chebyshev.theta (6*N : ℕ) := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast,
    primeSum, mangoldt, ← sum_sub_distrib]
  have hs : support N ⊆ Ioc 0 (6*N) := by
    intro n hn
    exact mem_Ioc.mpr ⟨(mem_Icc.mp hn).1, by have := (mem_Icc.mp hn).2; omega⟩
  refine (norm_sum_le _ _).trans (le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter (fun n => ¬ n.Prime) hs) (fun _ _ _ => vonMangoldt_nonneg)))
  rw [sum_filter]
  refine sum_le_sum fun n _ => ?_
  by_cases hp : n.Prime
  · simp [primeWeight, hp, vonMangoldt_apply_prime]
  · obtain ⟨hw, h1⟩ := weight_mem (by omega : 1 ≤ N) n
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
      (log_bound hN)
  calc
    _ ≤ (2 * Real.sqrt (6 * N) * Real.log (6 * N))^2 :=
      pow_le_pow_left₀ (norm_nonneg _) hb _
    _ = 24 * (N:ℝ) * Real.log (6 * N)^2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    _ ≤ 24 * (4 * (Nat.sqrt N : ℝ)^2) * (2 * Real.log (3 * (N:ℝ)))^2 := by
      have hs := GRHApplications.Arc.scale hn'
      have hp := Real.log_nonneg h6
      gcongr
    _ = 384 * (Nat.sqrt N : ℝ)^2 * Real.log (3 * (N:ℝ))^2 := by ring

theorem grid_identity (N r b : ℕ) (α : ℝ) (k : ℤ) :
    mangoldt N α - model N r b α =
      prefixSum N r b (α - (b:ℝ)/r - k) := by
  have h1 (n : ℕ) : phase (n * (α - (b:ℝ)/r - k)) = phase (n * (α - (b:ℝ)/r)) := by
    rw [mul_sub, show (n:ℝ)*k = ((↑n * k : ℤ) : ℝ) by push_cast; rfl, GRHApplications.Farey.phase_shift]
  have h2 (n : ℕ) : phase (n * ((b:ℝ)/r)) * phase (n * (α - (b:ℝ)/r)) = phase (n * α) := by
    rw [← phase_plus, ← mul_add, add_sub_cancel]
  rw [mangoldt, model, linearSum, mul_sum, ← sum_sub_distrib, prefixSum]
  apply sum_congr rfl
  intro n _
  rw [addWeight, h1, ← h2]
  ring

/-- Approximation on a full Dirichlet arc with a two-logarithm square loss. -/
theorem arc_explicit (hg : PrimitiveGRH) (N : ℕ) (hN : 16 ≤ N)
    (α : ℝ) (r b : ℕ) (k : ℤ) (hr : 1 ≤ r) (hu : r ≤ 2 * Nat.sqrt N)
    (hb : b ∈ residues r) (hβ : |α - (b:ℝ)/r - k| ≤ 1 / (2 * (Nat.sqrt N : ℝ) * r)) :
    ‖primeSum N α - model N r b α‖^2 ≤
      10^55 * (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^2 := by
  have hi := prefix_bound hg hN hr hu hb hβ N (by omega) le_rfl
  have hG := hi.trans (mul_le_mul_of_nonneg_left (GRHApplications.Arc.scale
    (show 1 ≤ N by omega)) (by positivity))
  rw [← grid_identity] at hG
  have hq : (1:ℝ) ≤ Nat.sqrt N := by exact_mod_cast Nat.sqrt_pos.mpr (show 0 < N by omega)
  have hp : ‖primeSum N α - mangoldt N α‖^2 ≤
      384 * (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^2 := by
    refine (power_error hN α).trans ?_
    gcongr
    norm_num
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (norm_sub_le_norm_sub_add_norm_sub _ (mangoldt N α) _) 2).trans ?_
  have h0 : 0 ≤ (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^2 := by positivity
  linarith only [hG, hp, h0, sq_nonneg
    (‖primeSum N α - mangoldt N α‖ - ‖mangoldt N α - model N r b α‖)]

end
end GRHApex.Flat
