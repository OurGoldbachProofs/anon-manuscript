import NoetherCalogeroMoserAndBrauerObstructions.NcmAlternating

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section
open Matrix Polynomial Finset
variable {n : ℕ} {K : Type*} [Field K]

/-- The right hand side of the integral orientation equation.
The index j here is one less than the subscript on the coefficient. -/
def orientationSeries (x : Fin n → K) : K :=
  ∑ j ∈ range (n/2), 4 ^ j * (spectral x).charpoly.coeff (n - 2 * (j+1))

theorem orientation_reverse (A : Matrix (Fin n) (Fin n) K) (h₂ : (2 : K) ≠ 0) :
    orientDet A = ∑ i ∈ range (n+1), (2 : K) ^ i * A.charpoly.coeff (n-i) := by
  rw [orientation_eval A h₂, eval_eq_sum_range, charpoly_natDegree_eq_dim, Fintype.card_fin,
    ← sum_range_reflect (fun i => A.charpoly.coeff i * (2 : K)⁻¹ ^ i), Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  have h : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Nat.add_sub_cancel, inv_pow, mul_left_comm, ← pow_sub₀ _ h₂ (Nat.sub_le n i),
    Nat.sub_sub_self h, mul_comm]

theorem orientation_even_sum (x : Fin n → K) (h₂ : (2 : K) ≠ 0) :
    orientDet (spectral x) =
      ∑ j ∈ range (n/2+1), (4 : K) ^ j * (spectral x).charpoly.coeff (n-2*j) := by
  let S := (range (n/2+1)).image (fun i => 2*i)
  have hs : S ⊆ range (n+1) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [mem_range] at hj ⊢
    omega
  rw [orientation_reverse _ h₂, ← sum_subset hs]
  · unfold S
    rw [sum_image (by intro i _ j _ h; change 2*i = 2*j at h; omega)]
    apply sum_congr rfl
    intro i _
    rw [pow_mul, show (2 : K)^2 = 4 by norm_num]
  · intro i hi h
    rw [mem_range] at hi
    have ho : Odd i := by
      by_cases ht : i % 2 = 0
      · exact (h (mem_image.mpr ⟨i/2,mem_range.mpr (by omega),by omega⟩)).elim
      exact ⟨i/2,by omega⟩
    have he := odd_coeff_zero x (t := i) (by rw [Fintype.card_fin]; omega) ho
    rw [Fintype.card_fin] at he
    rw [he,mul_zero]

theorem orientation_expansion (x : Fin n → K) :
    orientDet (spectral x) = 1 + 4 * orientationSeries x := by
  by_cases h : (2 : K) = 0
  · have h4 : (4 : K) = 0 := by rw [show (4 : K) = 2*2 by norm_num,h,mul_zero]
    simp [orientDet,h,h4]
  have ht := (spectral x).charpoly_monic.coeff_natDegree
  rw [charpoly_natDegree_eq_dim, Fintype.card_fin] at ht
  rw [orientation_even_sum x h, sum_range_succ', mul_zero, Nat.sub_zero, ht, pow_zero,
    one_mul, add_comm, orientationSeries, Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [pow_succ',mul_assoc]

theorem orientation_binary (x : Fin n → K) (h : (2 : K) = 0) (hn : 2 ≤ n) :
    orientationSeries x = (spectral x).charpoly.coeff (n-2) := by
  have h4 : (4 : K) = 0 := by rw [show (4 : K) = 2*2 by norm_num,h,mul_zero]
  rw [orientationSeries, sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simp
  · intro j _ hj
    rw [h4, zero_pow hj, zero_mul]

end

end NoetherCalogeroMoserAndBrauerObstructions
