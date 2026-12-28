import ZariskiCancellationCharZeroDimThree.ZczEFrobenius

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree

universe u v
variable {k : Type u} [CommRing k] {σ : Type v}

theorem exp_iter_pderiv_add (i : σ) (n : ℕ) (f g : MvPolynomial σ k) :
    (MvPolynomial.pderiv i)^[n] (f + g) =
      (MvPolynomial.pderiv i)^[n] f + (MvPolynomial.pderiv i)^[n] g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]

theorem exp_iter_pderiv_other (i j : σ) (h : j ≠ i) (n : ℕ) (f : MvPolynomial σ k) :
    (MvPolynomial.pderiv i)^[n] (f * MvPolynomial.X j) =
      (MvPolynomial.pderiv i)^[n] f * MvPolynomial.X j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne h,
      mul_zero, add_zero, Function.iterate_succ_apply']

theorem exp_iter_pderiv_self (i : σ) (n : ℕ) (f : MvPolynomial σ k) :
    (MvPolynomial.pderiv i)^[n + 1] (f * MvPolynomial.X i) =
      (MvPolynomial.pderiv i)^[n + 1] f * MvPolynomial.X i +
        ((n + 1 : ℕ) : MvPolynomial σ k) * (MvPolynomial.pderiv i)^[n] f := by
  induction n generalizing f with
  | zero => simp [mul_comm, add_comm]
  | succ n ih =>
    rw [Function.iterate_succ_apply, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self,
      mul_one, exp_iter_pderiv_add, ih, Function.iterate_succ_apply (MvPolynomial.pderiv i) (n + 1),
      ← Function.iterate_succ_apply (MvPolynomial.pderiv i) n f, Nat.cast_succ (n + 1),
      add_mul, one_mul, add_assoc]

/-- The ordinary coordinate differential is globally nilpotent in positive characteristic. -/
theorem exp_pderiv_nilpotent (i : σ) {p : ℕ} [CharP k p] (hp : 0 < p) (f : MvPolynomial σ k) :
    (MvPolynomial.pderiv i)^[p] f = 0 := by
  have he := exp_cast_zero_of_base (MvPolynomial σ k) (CharP.cast_eq_zero k p)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [Function.iterate_succ_apply, MvPolynomial.pderiv_C]
    exact Function.iterate_fixed (map_zero (MvPolynomial.pderiv i)) n
  | add _ _ hf hg => rw [exp_iter_pderiv_add, hf, hg, zero_add]
  | mul_X f j hf =>
    by_cases h : j = i
    · subst j
      rw [exp_iter_pderiv_self, he, hf, zero_mul, zero_mul, add_zero]
    · rw [exp_iter_pderiv_other i j h, hf, zero_mul]

end ZariskiCancellationCharZeroDimThree
