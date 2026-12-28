import ZariskiCancellationCharZeroDimThree.ZczETranslation
import Mathlib.Algebra.MvPolynomial.Variables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree

universe u v
variable {k : Type u} [CommRing k] {σ : Type v}

theorem expTranslate_zero_subset [DecidableEq σ] (p : MvPolynomial σ k)
    (s : Finset σ) (hp : ∀ i ∈ s, p ∈ expFixed (expTranslate k i)) :
    MvPolynomial.aeval (fun i => if i ∈ s then 0 else MvPolynomial.X i : σ → MvPolynomial σ k) p =
      p := by
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.aeval_X_left_apply]
  | @insert i s hi ih =>
    let f : MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
      MvPolynomial.aeval (fun j => if j ∈ s then 0 else MvPolynomial.X j)
    have eq :
        MvPolynomial.aeval (fun j => if j ∈ insert i s then 0 else MvPolynomial.X j) =
          expPoint (expTranslate k i) f (-MvPolynomial.X i) := by
      apply MvPolynomial.algHom_ext
      intro j
      by_cases h : j = i <;> simp [expTranslate_point, h, f, hi]
    rw [eq, expFixed_eval (hp i (Finset.mem_insert_self i s))]
    exact ih fun j hj => hp j (Finset.mem_insert_of_mem hj)

theorem expTranslate_fixed_constant [DecidableEq σ] (p : MvPolynomial σ k)
    (hp : ∀ i ∈ p.vars, p ∈ expFixed (expTranslate k i)) :
    algebraMap k (MvPolynomial σ k) (MvPolynomial.constantCoeff p) = p := by
  have h := expTranslate_zero_subset p p.vars hp
  rw [MvPolynomial.aeval_eq_constantCoeff_of_vars (by intro j hj; simp [hj])] at h
  exact h

/-- Arbitrary base rings and index sets, including finite fields and infinite sets of variables. -/
theorem ML_exp_polynomial (k : Type u) [CommRing k] (σ : Type v) :
    ML_exp k (MvPolynomial σ k) = ⊥ := by
  classical
  apply bot_unique
  intro p hp
  exact ⟨MvPolynomial.constantCoeff p, expTranslate_fixed_constant p
    fun i _ => ML_exp_le_fixed (expTranslate_isExpMap k i) hp⟩

theorem ML_exp_polynomial_iff (p : MvPolynomial σ k) :
    p ∈ ML_exp k (MvPolynomial σ k) ↔ ∃ a : k, MvPolynomial.C a = p := by
  rw [ML_exp_polynomial]
  rfl

end ZariskiCancellationCharZeroDimThree
