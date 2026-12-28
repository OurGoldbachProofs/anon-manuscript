import NoetherCalogeroMoserAndBrauerObstructions.NcmFSymmetric
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section

open MvPolynomial Matrix

variable (k : Type*) [Field k] (n : ℕ)

theorem rootVar_eval (p : MvPolynomial (Fin n) k) :
    aeval (rootVar k n) p = algebraMap _ (ratField k n) p := by
  have h := aeval_algebraMap_apply (ratField k n) (X : Fin n → MvPolynomial (Fin n) k) p
  rw [aeval_X_left] at h
  exact h

theorem elemVar_eq_esymm (i : Fin n) :
    elemVar k n i = (Finset.univ.val.map (rootVar k n)).esymm (i.val + 1) := by
  rw [elemVar, ← rootVar_eval, aeval_esymm_eq_multiset_esymm]

theorem diagonal_charpoly_coeff (i : Fin n) :
    (diagonal (rootVar k n)).charpoly.coeff (n - (i.val + 1)) =
      (-1) ^ (i.val + 1) * elemVar k n i := by
  let s := Finset.univ.val.map (rootVar k n)
  have hcard : s.card = n := by simp [s]
  have h := Multiset.prod_X_sub_C_coeff s (k := n - (i.val + 1)) (by rw [hcard]; exact Nat.sub_le _ _)
  rw [hcard, Nat.sub_sub_self i.isLt] at h
  rw [charpoly_diagonal, elemVar_eq_esymm, Finset.prod]
  unfold s at h
  rw [Multiset.map_map] at h
  exact h

theorem elemVar_mem_of_charpoly (K : IntermediateField k (ratField k n)) (i : Fin n)
    (h : (diagonal (rootVar k n)).charpoly.coeff (n - (i.val + 1)) ∈ K) :
    elemVar k n i ∈ K := by
  rw [diagonal_charpoly_coeff] at h
  have hm : (-1 : ratField k n) ^ (i.val + 1) ∈ K :=
    pow_mem (K.neg_mem K.one_mem) _
  have hq := K.div_mem h hm
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))] at hq
  exact hq

theorem symField_le_of_charpoly (K : IntermediateField k (ratField k n))
    (h : ∀ j : ℕ, (diagonal (rootVar k n)).charpoly.coeff j ∈ K) :
    symField k n ≤ K :=
  (symField_le_iff k n K).2 fun i => elemVar_mem_of_charpoly k n K i (h _)

end

end NoetherCalogeroMoserAndBrauerObstructions
