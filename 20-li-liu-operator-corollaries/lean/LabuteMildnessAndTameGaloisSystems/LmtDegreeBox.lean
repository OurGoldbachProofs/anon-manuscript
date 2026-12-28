import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.LinearAlgebra.Matrix.SchurComplement

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {σ K : Type} [Field K]

theorem maximal_exponent (P : MvPolynomial σ K) (hp : P ≠ 0) :
    ∃ t ∈ P.support, P.totalDegree = Finsupp.degree t := by
  obtain ⟨t,ht,hd⟩ := Finset.exists_mem_eq_sup _ (MvPolynomial.support_nonempty.mpr hp)
    (fun m : σ →₀ ℕ => m.sum fun _ e => e)
  exact ⟨t,ht,hd⟩

theorem box_witness [Finite σ] (P : MvPolynomial σ K) (S : σ → Finset K)
    (hp : P ≠ 0) (h : ∀ i, P.degreeOf i < (S i).card) :
    ∃ a : σ → K, (∀ i, a i ∈ S i) ∧ MvPolynomial.eval a P ≠ 0 := by
  obtain ⟨t,ht,hd⟩ := maximal_exponent P hp
  exact MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero P t (MvPolynomial.mem_support_iff.mp ht) hd S
    fun i => (MvPolynomial.monomial_le_degreeOf i ht).trans_lt (h i)

end LabuteMildnessAndTameGaloisSystems

end
