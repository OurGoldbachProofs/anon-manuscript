import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.LinearAlgebra.Matrix.SchurComplement

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

open MvPolynomial

variable {σ K : Type} [Field K]

theorem top_monomial (P : MvPolynomial σ K) (hp : P ≠ 0) :
    ∃ t ∈ P.support, P.totalDegree = Finsupp.degree t := by
  obtain ⟨t,ht,hd⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr hp)
    (fun m : σ →₀ ℕ => m.sum fun _ e => e)
  exact ⟨t,ht,hd⟩

theorem rectangular_descent [Finite σ] (P : MvPolynomial σ K) (S : σ → Finset K)
    (hp : P ≠ 0) (h : ∀ i, P.degreeOf i < (S i).card) :
    ∃ a : σ → K, (∀ i, a i ∈ S i) ∧ eval a P ≠ 0 := by
  obtain ⟨t,ht,hd⟩ := top_monomial P hp
  exact combinatorial_nullstellensatz_exists_eval_ne_zero P t (mem_support_iff.mp ht) hd S
    fun i => (monomial_le_degreeOf i ht).trans_lt (h i)

end BostonMarkinMinimalRamificationLifting

end
