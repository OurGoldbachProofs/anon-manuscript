import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section

namespace Universal.Spec
open Finset
open scoped ComplexConjugate Classical

/-- Multiplicative complex characters, written on the additive type synonym. -/
abbrev Dual (G : Type) [CommGroup G] := AddChar (Additive G) ℂ

variable {G Q S : Type} [CommGroup G] [Fintype S]

section
variable [CommGroup Q]
def wave (x : S → G) (χ : Dual G) : ℂ := ∑ i, χ (Additive.ofMul (x i))

def coeff (n : Q → ℕ) [Fintype Q] (χ : Dual Q) : ℂ :=
  ∑ c, (n c : ℂ) * χ (Additive.ofMul c)

end

def load (y : S → Q) (c : Q) := Fintype.card {i // y i = c}

variable [Fintype Q]

theorem total (y : S → Q) : ∑ c, load y c = Fintype.card S := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv y), Fintype.card_sigma]
  rfl

section
variable [CommGroup Q]
theorem regroup (y : S → Q) (χ : Dual Q) :
    wave y χ = coeff (load y) χ := by
  unfold wave coeff
  rw [← Fintype.sum_fiberwise y]
  apply sum_congr rfl
  intro c _
  have hh (i : {i // y i = c}) : y i.val = c := i.property
  simp [load, hh]

theorem orthog (χ : Dual Q) (hχ : χ ≠ 0) :
    ∑ c : Q, χ (Additive.ofMul c) = 0 :=
  (Equiv.sum_comp Additive.ofMul χ).trans (AddChar.sum_eq_zero_iff_ne_zero.mpr hχ)

/-- The complete second moment with unnormalized Fourier transform. -/
theorem parseval (n : Q → ℕ) :
    ∑ χ : Dual Q, ‖coeff n χ‖ ^ 2 = (Fintype.card Q : ℝ) * ∑ c, (n c : ℝ) ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
  simp only [Complex.ofReal_pow, Complex.ofReal_natCast]
  have pair (a b : Q) :
      ∑ χ : Dual Q, ((n a : ℂ) * χ (Additive.ofMul a)) *
        conj ((n b : ℂ) * χ (Additive.ofMul b)) =
        if a = b then (Fintype.card Q : ℂ) * n a ^ 2 else 0 := by
    simp only [map_mul, map_natCast, ← AddChar.map_neg_eq_conj,
      mul_mul_mul_comm (n a : ℂ) _ (n b : ℂ) _, ← AddChar.map_add_eq_mul, ← mul_sum,
      ← sub_eq_add_neg, AddChar.sum_apply_eq_ite, sub_eq_zero, Additive.ofMul.injective.eq_iff]
    by_cases h : a = b
    · subst b
      simp [sq, mul_comm]
    · simp [h]
  have idn (z : ℂ) : (‖z‖ : ℂ) ^ 2 = z * conj z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  simp_rw [idn, coeff, map_sum]
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  simp_rw [pair]
  simp

end

theorem collision (y : S → Q) (b : ℕ) (h : ∀ c, load y c ≤ b) :
    ∑ c, load y c ^ 2 ≤ Fintype.card S * b := by
  conv_rhs => rw [← total y, sum_mul]
  exact sum_le_sum fun c _ => by rw [sq]; exact Nat.mul_le_mul_left _ (h c)

theorem exactDeficit (y : S → Q) (b : ℕ) (h : ∀ c, load y c ≤ b) :
    ∑ c, (b - load y c) = Fintype.card Q * b - Fintype.card S := by
  rw [sum_tsub_distrib _ (fun c _ => h c), total]
  simp

theorem capacity (y : S → Q) (b : ℕ) (h : ∀ c, load y c ≤ b) :
    Fintype.card S ≤ Fintype.card Q * b := by
  rw [← total y]
  simpa using sum_le_sum (s := univ) fun c _ => h c

theorem saturated (y : S → Q) (b : ℕ) (h : ∀ c, load y c ≤ b) :
    Fintype.card S = Fintype.card Q * b ↔ ∀ c, load y c = b := by
  rw [← total y, ← show ∑ _c : Q, b = Fintype.card Q * b by simp,
    sum_eq_sum_iff_of_le (fun c _ => h c)]
  simp

variable [CommGroup Q]
theorem peak (y : S → Q) (b : ℕ) (h : ∀ c, load y c ≤ b)
    (χ : Dual Q) (hχ : χ ≠ 0) :
    ‖wave y χ‖ ≤ ((Fintype.card Q * b - Fintype.card S : ℕ) : ℝ) := by
  have key : coeff (fun c => b - load y c) χ = -wave y χ := by
    rw [regroup]
    simp only [coeff, Nat.cast_sub (h _), sub_mul, sum_sub_distrib, ← mul_sum, orthog χ hχ,
      mul_zero, zero_sub]
  rw [← norm_neg, ← key, ← exactDeficit y b h, Nat.cast_sum]
  unfold coeff
  refine (norm_sum_le _ _).trans (sum_le_sum fun c _ => ?_)
  simp [χ.norm_apply]

theorem zeroWave {R : Type} [CommGroup R] (y : S → R) : wave y 0 = Fintype.card S := by
  simp [wave]

theorem energy (y : S → Q) (b : ℕ) (h : ∀ c, load y c ≤ b) :
    ∑ χ ∈ (univ : Finset (Dual Q)).erase 0, ‖wave y χ‖ ^ 2 ≤
      (Fintype.card S : ℝ) * ↑(Fintype.card Q * b - Fintype.card S : ℕ) := by
  have he : ∑ χ : Dual Q, ‖wave y χ‖ ^ 2 =
      (Fintype.card Q : ℝ) * ∑ c, (load y c : ℝ) ^ 2 := by
    simp_rw [regroup]
    exact parseval _
  rw [← add_sum_erase _ _ (mem_univ (0 : Dual Q)), zeroWave, Complex.norm_natCast] at he
  have hc : ∑ c, (load y c : ℝ) ^ 2 ≤ (Fintype.card S : ℝ) * b := by
    exact_mod_cast collision y b h
  rw [Nat.cast_sub (capacity y b h), Nat.cast_mul]
  linarith only [he, mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) (Fintype.card Q))]

end Universal.Spec
