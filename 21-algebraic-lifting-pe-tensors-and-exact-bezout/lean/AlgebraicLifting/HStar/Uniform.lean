import AlgebraicLifting.HStar.Numerator

/-! Unimodality for powers of a finite geometric sum, with zero-extended integer indices. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar
open Ehrhart MixedVolume Finset Polynomial
open scoped Pointwise

/-- Coefficients outside the nonnegative degrees vanish. -/
def padded (p : ℝ[X]) (j : ℤ) := if 0 ≤ j then p.coeff j.toNat else 0

theorem shift_coeff (p : ℝ[X]) (a j : ℕ) :
    (X ^ a * p).coeff j = padded p ((j : ℤ) - a) := by
  simp [coeff_X_pow_mul',padded]

theorem shift_signed (p : ℝ[X]) (a : ℕ) (j : ℤ) :
    padded (X ^ a * p) j = padded p (j - a) := by
  by_cases hj : 0 ≤ j
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hj
    simpa [padded] using shift_coeff p a n
  simp only [padded,ite_eq_right hj,ite_eq_right (show ¬ 0 ≤ j - a by omega)]

def uniform (t : ℕ) : ℝ[X] := ∑ a ∈ range t, X ^ a

theorem convolution (t : ℕ) (p : ℝ[X]) (j : ℤ) :
    padded (uniform t * p) j = ∑ a ∈ range t, padded p (j - a) := by
  simp_rw [← shift_signed]
  rw [uniform,sum_mul]
  by_cases hj : 0 ≤ j <;> simp [padded,hj]

/-- Moving the window by one leaves only the two endpoint terms. -/
theorem moving_sum (f : ℤ → ℝ) (t : ℕ) (j : ℤ) :
    (∑ a ∈ range t, f (j + 1 - a)) + f (j + 1 - t) =
      (∑ a ∈ range t, f (j - a)) + f (j + 1) := by
  have h := Finset.sum_range_succ' (fun a => f (j + 1 - a)) t
  rw [Finset.sum_range_succ] at h
  simpa using h

def SymmetricRow (f : ℤ → ℝ) (m : ℤ) : Prop :=
  (∀ j, f (m-j) = f j) ∧ ∀ i j, i ≤ j → i+j ≤ m → f i ≤ f j

theorem symmetric_of_step (f : ℤ → ℝ) (m : ℤ) (hs : ∀ j, f (m-j) = f j)
    (hm : ∀ j, j+j+1 ≤ m → f j ≤ f (j+1)) : SymmetricRow f m := by
  have h (i j : ℤ) (hij : i ≤ j) (hj : j + j ≤ m) : f i ≤ f j := by
    obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j-i by omega)
    have he : j = i + n := by omega
    subst j
    clear hn hij
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Int.natCast_succ,← add_assoc]
      exact (ih (by omega)).trans (hm _ (by omega))
  refine ⟨hs,fun i j hij hsum => ?_⟩
  by_cases hj : j+j ≤ m
  · exact h i j hij hj
  rw [← hs j]
  exact h i (m-j) (by omega) (by omega)

theorem symmetric_window {f : ℤ → ℝ} {m : ℤ} (hf : SymmetricRow f m)
    {t : ℕ} (ht : 0 < t) :
    SymmetricRow (fun j => ∑ a ∈ range t, f (j-a)) (m + (t-1 : ℤ)) := by
  apply symmetric_of_step
  · intro j
    rw [← Finset.sum_range_reflect (fun a => f (j-a))]
    apply sum_congr rfl
    intro a ha
    rw [show m + ((t : ℤ) - 1) - j - a = m - (j - (↑(t-1-a : ℕ) : ℤ)) by
      have := mem_range.mp ha
      omega,hf.1]
  intro j hj
  have h := hf.2 (j+1-t) (j+1) (by omega) (by omega)
  linarith only [moving_sum f t j,h]

theorem uniform_unimodal {t : ℕ} (ht : 0 < t) (n : ℕ) :
    SymmetricRow (padded (uniform t ^ n)) ((n : ℤ) * (t-1)) := by
  induction n with
  | zero =>
    have h (j : ℤ) : padded 1 j = if j = 0 then 1 else 0 := by
      simp only [padded,Polynomial.coeff_one]
      split_ifs <;> first | rfl | omega
    rw [pow_zero,Int.natCast_zero,zero_mul]
    apply symmetric_of_step
    · intro j
      simp [h]
    intro j hj
    rw [h,h,ite_eq_right (show j ≠ 0 by omega)]
    split <;> norm_num
  | succ n ih =>
    rw [Int.natCast_succ,add_mul,one_mul,pow_succ',
      show padded (uniform t * uniform t ^ n) =
        (fun j => ∑ a ∈ range t, padded (uniform t ^ n) (j-a)) from
      funext (convolution t (uniform t ^ n))]
    exact symmetric_window ih ht

theorem weighted_uniform (p : ℝ[X]) {n : ℕ} (hn : p.natDegree < n) (t j : ℕ) :
    (p * uniform t ^ n).coeff j =
      ∑ a ∈ range n, p.coeff a * padded (uniform t ^ n) ((j : ℤ) - a) := by
  calc
    _ = ((∑ a ∈ range n, C (p.coeff a) * X ^ a) * uniform t ^ n).coeff j := by
      rw [← p.as_sum_range_C_mul_X_pow' hn]
    _ = _ := by
      rw [sum_mul,finsetSum_coeff]
      exact sum_congr rfl fun a _ => by rw [mul_assoc,coeff_C_mul,shift_coeff]

theorem weighted_rising {p : ℝ[X]} {n t i j : ℕ} (hn : p.natDegree < n)
    (hp : ∀ a, 0 ≤ p.coeff a) (ht : 0 < t) (hij : i ≤ j) (hm : i+j ≤ n*(t-1)) :
    (p * uniform t ^ n).coeff i ≤ (p * uniform t ^ n).coeff j := by
  rw [weighted_uniform p hn,weighted_uniform p hn]
  have hm' : (i : ℤ) + j ≤ (n : ℤ)*((t : ℤ)-1) := by
    rw [show (t : ℤ) - 1 = ↑(t-1 : ℕ) by omega]
    exact_mod_cast hm
  apply sum_le_sum
  intro a _
  exact mul_le_mul_of_nonneg_left ((uniform_unimodal ht n).2 _ _ (by omega) (by omega)) (hp a)

end AlgebraicLifting.HStar
