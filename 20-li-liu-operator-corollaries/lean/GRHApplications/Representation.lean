module

public import GRHApplications.Fourier
public import GRHApplications.Singular
public import GRHApplications.Exceptions

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApplications
noncomputable section
open GRHPillars Finset

open scoped ComplexConjugate Classical

def shiftedWeight (q a n : ℕ) : ℂ := centre q a * phase (-(n:ℝ) * ((a:ℝ)/q))

def primeWeight (n : ℕ) : ℂ := if n.Prime then (Real.log n : ℂ) else 0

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

theorem coeff_square (s : Finset ℕ) (w : ℕ → ℂ) (m : ℕ) :
    coeff (fun x => poly s w x ^ 2) m =
      ∑ i ∈ s, ∑ j ∈ s, if i+j = m then w i * w j else 0 := by
  let T := fun (i j : ℕ) (x : ℝ) => w i * w j * phase ((↑(i+j) : ℝ) * x)
  have ht (i j) : Continuous (T i j) := (freq_cont (i+j)).const_mul _
  have he (x) : poly s w x ^ 2 = ∑ i ∈ s, ∑ j ∈ s, T i j x := by
    rw [sq, poly, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold T
    rw [Nat.cast_add, add_mul, phase_plus]
    ring
  simp_rw [he]
  rw [coeff_sum s (fun i x => ∑ j ∈ s, T i j x)
    (fun i _ => continuous_finsetSum _ fun j _ => ht i j)]
  refine sum_congr rfl fun i _ => ?_
  rw [coeff_sum s (T i) (fun j _ => ht i j)]
  refine sum_congr rfl fun j _ => ?_
  simp only [coeff, T, mul_assoc, intervalIntegral.integral_const_mul, orthogonal_phase]
  split <;> simp

def pairMass (N m : ℕ) : ℝ :=
  ∑ i ∈ block N, ∑ j ∈ block N, if i+j = m then (1:ℝ) else 0

theorem pairMass_lower {N m : ℕ} (hl : 4*N ≤ m) (hu : m ≤ 8*N) :
    (N:ℝ) ≤ pairMass N m := by
  let f := fun i => ∑ j ∈ block N, if i+j = m then (1:ℝ) else 0
  have hf (i) : 0 ≤ f i := sum_nonneg fun _ _ => by split <;> norm_num
  have hs : Icc (2*N) (3*N) ⊆ block N := by
    intro n hn
    simp only [block, mem_Icc] at *
    omega
  calc
    _ ≤ ∑ _i ∈ Icc (2*N) (3*N), (1:ℝ) := by
      rw [sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
      exact_mod_cast (show N ≤ 3*N+1-2*N by omega)
    _ ≤ ∑ i ∈ Icc (2*N) (3*N), f i := by
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_Icc.mp hi
      have hj : m-i ∈ block N := mem_Icc.mpr (by omega)
      unfold f
      refine le_trans ?_ (single_le_sum (f := fun j => if i+j = m then (1:ℝ) else 0)
        (fun _ _ => by split <;> norm_num) hj)
      rw [ite_eq_left (show i+(m-i)=m by omega)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hf i)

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

theorem coeff_prime_zero {N m : ℕ}
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p+q) :
    coeff (fun x => primeSum N x ^ 2) m = 0 := by
  change coeff (fun x => poly (block N) primeWeight x ^ 2) m = _
  rw [coeff_square]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  unfold primeWeight
  split_ifs with hij hi hj
  · exact (h ⟨i, j, hi, hj, hij.symm⟩).elim
  all_goals simp

def discrepancy (N : ℕ) (x : ℝ) : ℂ := modelSquare N x - primeSum N x ^ 2

theorem discrepancy_cont (N : ℕ) : Continuous (discrepancy N) :=
  (modelSquare_cont N).sub ((prime_cont N).pow 2)

theorem discrepancy_coeff_lower :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ m ∈ exceptions (4*N) (8*N),
      (N:ℝ) / 2 ≤ ‖coeff (discrepancy N) m‖ := by
  obtain ⟨N₀, h⟩ := singular_lower
  refine ⟨N₀, ?_⟩
  intro N hN m hm
  obtain ⟨hm', he, hn⟩ := mem_filter.mp hm
  obtain ⟨hl, hu⟩ := mem_Icc.mp hm'
  have hs := h N hN m hl hu he
  have hz : coeff (discrepancy N) m =
      coeff (modelSquare N) m - coeff (fun x => primeSum N x ^ 2) m := by
    simp only [discrepancy, coeff, sub_mul]
    have hc := Complex.continuous_conj.comp (freq_cont m)
    exact intervalIntegral.integral_sub (((modelSquare_cont N).mul hc).intervalIntegrable _ _)
      ((((prime_cont N).pow 2).mul hc).intervalIntegrable _ _)
  rw [hz, coeff_prime_zero hn, sub_zero, coeff_modelSquare]
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.re_ofReal_mul, div_eq_mul_one_div]
  exact mul_le_mul (pairMass_lower hl hu) hs (by norm_num)
    ((Nat.cast_nonneg _).trans (pairMass_lower hl hu))

theorem exception_bessel :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ((exceptions (4*N) (8*N)).card : ℝ) * ((N:ℝ) / 2)^2 ≤
      ∫ x in (0:ℝ)..1, ‖discrepancy N x‖^2 := by
  obtain ⟨N₀, h⟩ := discrepancy_coeff_lower
  refine ⟨N₀, fun N hN => ?_⟩
  refine le_trans ?_ (coeff_bessel (exceptions (4*N) (8*N)) _ (discrepancy_cont N))
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun m hm => pow_le_pow_left₀ (by positivity) (h N hN m hm) 2

end
end GRHApplications
