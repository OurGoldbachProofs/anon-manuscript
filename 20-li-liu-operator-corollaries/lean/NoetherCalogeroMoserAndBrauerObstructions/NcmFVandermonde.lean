import NoetherCalogeroMoserAndBrauerObstructions.NcmFPairs
import NoetherCalogeroMoserAndBrauerObstructions.NcmFGenerator

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section

open Equiv.Perm

variable (k : Type*) [Field k] (n : ℕ)

/-- The oriented Vandermonde product, in the order smaller index minus larger. -/
def orientedProduct : ratField k n :=
  ∏ a ∈ finPairsLT n, (rootVar k n a.2 - rootVar k n a.1)

theorem orientedProduct_nonzero : orientedProduct k n ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro a ha
  exact sub_ne_zero.mpr ((rootVar_injective k n).ne (mem_finPairsLT.mp ha).ne)

theorem permAction_orientedProduct (σ : Equiv.Perm (Fin n)) :
    permAction k n σ (orientedProduct k n) =
      coeffSign (ratField k n) (sign σ) * orientedProduct k n := by
  simp only [orientedProduct, map_prod, map_sub, permAction_rootVar]
  exact product_skew_relabel σ (fun i j => rootVar k n i - rootVar k n j)
    fun _ _ _ => (neg_sub _ _).symm

theorem orientedProduct_mem_alt : orientedProduct k n ∈ altField k n := by
  apply (mem_altField k n _).mpr
  intro σ hσ
  rw [permAction_orientedProduct, hσ, map_one, one_mul]

theorem discriminant_mem_sym : orientedProduct k n ^ 2 ∈ symField k n := by
  apply (mem_symField k n _).mpr
  intro σ
  rw [map_pow, permAction_orientedProduct, mul_pow, ← map_pow, sq, Int.units_mul_self,
    map_one, one_mul]

theorem orientedProduct_odd_ne (h : (2 : k) ≠ 0) (τ : Equiv.Perm (Fin n))
    (hτ : sign τ = -1) :
    permAction k n τ (orientedProduct k n) ≠ orientedProduct k n := by
  have h' : (2 : ratField k n) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff (algebraMap k (ratField k n))
      (algebraMap k (ratField k n)).injective).mpr h
  rw [permAction_orientedProduct, hτ, coeffSign_negative, neg_one_mul]
  intro he
  exact (mul_ne_zero h' (orientedProduct_nonzero k n)) (by
    rw [two_mul]
    exact (congrArg (· + orientedProduct k n) he.symm).trans (neg_add_cancel _))

theorem altField_eq_adjoin_vandermonde (hn : 2 ≤ n) (h : (2 : k) ≠ 0) :
    altField k n = IntermediateField.adjoin k
      (insert (orientedProduct k n) (Set.range (elemVar k n))) := by
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨τ, hτ⟩ := sign_surjective (Fin n) (-1)
  exact altField_eq_adjoin_generator k n _ (orientedProduct_mem_alt k n) τ hτ
    (orientedProduct_odd_ne k n h τ hτ)

end

end NoetherCalogeroMoserAndBrauerObstructions
