import AlgebraicLifting.Core.Torus

/-! # Deficit and the Fourier transform of coset loads -/
noncomputable section
namespace AlgebraicLifting.Core.Spectrum
open Finset
open scoped Classical ComplexConjugate
variable {A S : Type} [AddCommGroup A] [Fintype A]

def coeff (n : A → ℕ) (χ : AddChar A ℂ) : ℂ := ∑ a, (n a : ℂ) * χ a

def energy (n : A → ℕ) : ℝ := ∑ χ ∈ univ.erase (0 : AddChar A ℂ), ‖coeff n χ‖ ^ 2

def deficit (n : A → ℕ) (B : ℕ) := Fintype.card A * B - ∑ a, n a

omit [AddCommGroup A] in
theorem deficit_sum (n : A → ℕ) {B : ℕ} (h : ∀ a, n a ≤ B) :
    ∑ a, (B - n a) = deficit n B := by
  rw [sum_tsub_distrib _ (fun i _ => h i)]
  simp [deficit]

theorem characterBound (n : A → ℕ) {B : ℕ} (h : ∀ a, n a ≤ B)
    (χ : AddChar A ℂ) (hχ : χ ≠ 0) : ‖coeff n χ‖ ≤ (deficit n B : ℝ) := by
  have he : ∑ a, ((B - n a : ℕ) : ℂ) * χ a = -coeff n χ := by
    simp only [Nat.cast_sub (h _),sub_mul,sum_sub_distrib,← mul_sum,
      AddChar.sum_eq_zero_iff_ne_zero.mpr hχ, mul_zero,zero_sub,coeff]
  rw [← norm_neg, ← he, ← deficit_sum n h, Nat.cast_sum]
  refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun a _ => ?_)
  rw [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_natCast]

theorem parseval (n : A → ℕ) :
    ∑ χ : AddChar A ℂ, ‖coeff n χ‖ ^ 2 =
      (Fintype.card A : ℝ) * ∑ a, (n a : ℝ) ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow]
  have h (χ : AddChar A ℂ) :
      (‖coeff n χ‖ : ℂ) ^ 2 = ∑ a, ∑ b, (n a : ℂ) * n b * χ (a-b) := by
    rw [← Complex.ofReal_pow,Complex.sq_norm,← Complex.mul_conj, coeff, map_sum, sum_mul]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    rw [map_mul, Complex.conj_natCast, sub_eq_add_neg, AddChar.map_add_eq_mul,
      AddChar.map_neg_eq_conj]
    ring
  simp_rw [h]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  simp only [← mul_sum, AddChar.sum_apply_eq_ite, sub_eq_zero, mul_ite, mul_zero,
    sum_ite_eq, mem_univ, ↓reduceIte]
  ring

theorem energyFormula (n : A → ℕ) :
    energy n = (Fintype.card A : ℝ) * (∑ a, (n a : ℝ) ^ 2) - ((∑ a, n a : ℕ) : ℝ) ^ 2 := by
  have he : coeff n 0 = ((∑ a, n a : ℕ) : ℂ) := by simp [coeff]
  rw [eq_sub_iff_add_eq, ← parseval, energy, ← Complex.norm_natCast (∑ a, n a), ← he]
  exact sum_erase_add _ (fun χ => ‖coeff n χ‖ ^ 2) (mem_univ _)

theorem energyBound (n : A → ℕ) {B : ℕ} (h : ∀ a, n a ≤ B) :
    energy n ≤ ((∑ a, n a : ℕ) : ℝ) * deficit n B := by
  have hu : ∑ a, n a ≤ Fintype.card A * B := by
    simpa using sum_le_sum (s := univ) (fun a _ => h a)
  have hh : ∑ a, (n a : ℝ) ^ 2 ≤ ((∑ a, n a : ℕ) : ℝ) * B := by
    rw [Nat.cast_sum,sum_mul]
    exact sum_le_sum fun a _ => by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast h a) (by positivity)
  rw [energyFormula,deficit,Nat.cast_sub hu,Nat.cast_mul]
  nlinarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (Fintype.card A))]

variable [Fintype S]

def load (x : S → A) (a : A) := Fintype.card {s // x s = a}

omit [AddCommGroup A] in
theorem load_sum (x : S → A) : ∑ a, load x a = Fintype.card S := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv x),Fintype.card_sigma]
  rfl

theorem load_coeff (x : S → A) (χ : AddChar A ℂ) : coeff (load x) χ = ∑ s, χ (x s) := by
  rw [← Fintype.sum_fiberwise x (fun s => χ (x s))]
  apply sum_congr rfl
  intro a _
  have h (s : {s // x s = a}) : χ (x s.val) = χ a := congrArg χ s.property
  simp only [h,sum_const,card_univ,nsmul_eq_mul,load]

theorem one_missing [DecidableEq A] (B : ℕ) (a : A) (χ : AddChar A ℂ) (hχ : χ ≠ 0) :
    ‖coeff (fun b => if b = a then 0 else B) χ‖ = (B : ℝ) := by
  have hh : coeff (fun b => if b = a then 0 else B) χ + (B : ℂ) * χ a = 0 := by
    calc
      _ = ∑ b, ((if b = a then 0 else B : ℕ) : ℂ) * χ b +
          ∑ b, (if b = a then (B : ℂ) * χ b else 0) := by simp [coeff]
      _ = ∑ b, (B : ℂ) * χ b := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun b _ => by split <;> simp
      _ = 0 := by rw [← mul_sum,AddChar.sum_eq_zero_iff_ne_zero.mpr hχ,mul_zero]
  rw [eq_neg_of_add_eq_zero_left hh,norm_neg,norm_mul,χ.norm_apply,mul_one,Complex.norm_natCast]

end AlgebraicLifting.Core.Spectrum
