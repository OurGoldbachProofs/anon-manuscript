module

/- Weighted versions of GRHApplications.Representation and Mass (Apache-2.0).
   Parseval compares tapered and untapered polynomials before summing the rows. -/
public import GRHDeep.BinaryWeight
public import GRHDeep.BinaryRankin

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeep.Weighted
noncomputable section
open GRHPillars GRHApplications Finset
open scoped ComplexConjugate Classical

def tapered (N : ℕ) (w : ℕ → ℂ) (n : ℕ) : ℂ := (weight N n : ℂ) * w n

theorem model_eq_poly (N q a : ℕ) :
    model N q a = poly (block N) (tapered N (shiftedWeight q a)) := by
  funext x
  rw [model, linearSum, poly, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [tapered, shiftedWeight, show (n:ℝ) * (x - a/q) =
    -(n:ℝ) * (a/q) + n*x by ring, phase_plus]
  ring

theorem model_cont (N q a : ℕ) : Continuous (model N q a) :=
  (model_eq_poly N q a).symm ▸ poly_cont (block N) (tapered N (shiftedWeight q a))

theorem prime_cont (N : ℕ) : Continuous (primeSum N) :=
  poly_cont (block N) (tapered N primeWeight)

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
    (∫ x in (0:ℝ)..1, ‖poly (block N) (tapered N w) x‖^2) ≤
      ∫ x in (0:ℝ)..1, ‖poly (block N) w x‖^2 := by
  rw [poly_parseval, poly_parseval]
  refine sum_le_sum fun n hn => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  obtain ⟨hl,hu⟩ := weight_mem hN hn
  rw [tapered, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl]
  exact mul_le_of_le_one_left (norm_nonneg _) hu

theorem model_mass_row {N q : ℕ} (hN : 16 ≤ N) :
    (∫ x in (0:ℝ)..1, ∑ a ∈ residues q, ‖model N q a x‖^2) ≤
      ∫ x in (0:ℝ)..1, ∑ a ∈ residues q, ‖GRHApplications.model N q a x‖^2 := by
  rw [intervalIntegral.integral_finsetSum (f := fun a x => ‖model N q a x‖^2)
    (fun a _ => ((model_cont N q a).norm.pow 2).intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (f := fun a x => ‖GRHApplications.model N q a x‖^2)
    (fun a _ => ((GRHApplications.model_cont N q a).norm.pow 2).intervalIntegrable _ _)]
  refine sum_le_sum fun a _ => ?_
  rw [model_eq_poly, GRHApplications.model_eq_poly]
  exact poly_mass hN _

theorem model_mass {N : ℕ} (hN : 16 ≤ N) :
    (∫ x in (0:ℝ)..1, modelMass N x) ≤ ∫ x in (0:ℝ)..1, GRHApplications.modelMass N x := by
  let f := fun q x => ∑ a ∈ residues q, ‖model N q a x‖^2
  let g := fun q x => ∑ a ∈ residues q, ‖GRHApplications.model N q a x‖^2
  have hf (q) : Continuous (f q) :=
    continuous_finsetSum _ fun a _ => (model_cont N q a).norm.pow 2
  have hg (q) : Continuous (g q) :=
    continuous_finsetSum _ fun a _ => (GRHApplications.model_cont N q a).norm.pow 2
  unfold modelMass GRHApplications.modelMass
  rw [intervalIntegral.integral_finsetSum (f := f) (fun q _ => (hf q).intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (f := g) (fun q _ => (hg q).intervalIntegrable _ _)]
  exact sum_le_sum fun _ _ => model_mass_row hN

theorem total_mass {N : ℕ} (hN : 16 ≤ N) :
    (∫ x in (0:ℝ)..1, totalMass N x) ≤ 96 * N * Real.log (3 * (N:ℝ)) := by
  refine le_trans ?_ (GRHApplications.total_mass hN)
  unfold totalMass GRHApplications.totalMass
  rw [intervalIntegral.integral_add (f := fun x => ‖primeSum N x‖^2)
    (((prime_cont N).norm.pow 2).intervalIntegrable _ _)
    ((modelMass_cont N).intervalIntegrable _ _),
    intervalIntegral.integral_add (f := fun x => ‖GRHApplications.primeSum N x‖^2)
    (((GRHApplications.prime_cont N).norm.pow 2).intervalIntegrable _ _)
    ((GRHApplications.modelMass_cont N).intervalIntegrable _ _)]
  exact add_le_add (poly_mass hN primeWeight) (model_mass hN)

def pairMass (N m : ℕ) : ℝ :=
  ∑ i ∈ block N, ∑ j ∈ block N, if i+j = m then weight N i * weight N j else 0

/-- For N/2 or more consecutive values of i both i and m-i lie
in the central portion where the taper is bounded below. -/
theorem pairMass_lower {N m : ℕ} (hN : 16 ≤ N) (hl : 4*N ≤ m) (hu : m ≤ 8*N) :
    (N:ℝ) / 1000 ≤ pairMass N m := by
  let A := Icc (m/2) (m/2+N/2)
  let f := fun i j : ℕ => if i+j = m then weight N i * weight N j else 0
  have hf (i : ℕ) (hi : i ∈ block N) (j : ℕ) (hj : j ∈ block N) : 0 ≤ f i j := by
    unfold f
    split
    · exact mul_nonneg (weight_mem hN hi).1 (weight_mem hN hj).1
    exact le_rfl
  have hs : A ⊆ block N := by
    intro i hi
    have := mem_Icc.mp hi
    exact mem_Icc.mpr (by omega)
  have hcard : (N:ℝ) ≤ 2 * A.card := by
    have h : N ≤ 2*A.card := by unfold A; rw [Nat.card_Icc]; omega
    exact_mod_cast h
  calc
    _ ≤ ∑ _i ∈ A, ((1:ℝ)/20)*(1/20) := by
      rw [sum_const, nsmul_eq_mul]
      linarith only [hcard, Nat.cast_nonneg (α := ℝ) N]
    _ ≤ ∑ i ∈ A, ∑ j ∈ block N, f i j := by
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_Icc.mp hi
      have hj : m-i ∈ block N := mem_Icc.mpr (by omega)
      refine le_trans ?_ (single_le_sum (hf i (hs hi)) hj)
      unfold f
      rw [ite_eq_left (show i+(m-i)=m by omega)]
      exact mul_le_mul (weight_lower hN (by omega) (by omega)) (weight_lower hN (by omega) (by omega))
        (by norm_num) (weight_mem hN (hs hi)).1
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun i hi _ => sum_nonneg (hf i hi))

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
      rw [Complex.ofReal_mul, tapered, tapered, shiftedWeight, shiftedWeight, Nat.cast_add,
        neg_add, add_mul, phase_plus]
      ring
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

theorem coeff_prime_zero {N m : ℕ}
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p+q) :
    coeff (fun x => primeSum N x ^ 2) m = 0 := by
  change coeff (fun x => poly (block N) (tapered N primeWeight) x ^ 2) m = _
  rw [coeff_square]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  unfold tapered primeWeight
  split_ifs with hij hi hj
  · exact (h ⟨i, j, hi, hj, hij.symm⟩).elim
  all_goals simp

theorem coefficient (N : ℕ) (hN : (10^38)^2 ≤ N) (m : ℕ) (hm : m ∈ exceptions (4*N) (8*N)) :
    (N:ℝ) / 2000 ≤ ‖coeff (discrepancy N) m‖ := by
  obtain ⟨hm', he, hn⟩ := mem_filter.mp hm
  obtain ⟨hl, hu⟩ := mem_Icc.mp hm'
  have hs := Binary.singular_explicit N hN m hl hu he
  have hz : coeff (discrepancy N) m =
      coeff (modelSquare N) m - coeff (fun x => primeSum N x ^ 2) m := by
    simp only [discrepancy, coeff, sub_mul]
    have hc := Complex.continuous_conj.comp (freq_cont m)
    exact intervalIntegral.integral_sub (((modelSquare_cont N).mul hc).intervalIntegrable _ _)
      ((((prime_cont N).pow 2).mul hc).intervalIntegrable _ _)
  rw [hz, coeff_prime_zero hn, sub_zero, coeff_modelSquare]
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.re_ofReal_mul, show (N:ℝ)/2000 = ((N:ℝ)/1000)*(1/2) by ring]
  have hpair := pairMass_lower (le_trans (by norm_num) hN) hl hu
  exact mul_le_mul hpair hs (by norm_num) (le_trans (by positivity) hpair)

end
end GRHDeep.Weighted
