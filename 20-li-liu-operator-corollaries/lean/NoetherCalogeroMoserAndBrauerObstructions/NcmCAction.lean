import NoetherCalogeroMoserAndBrauerObstructions.NcmCOrthogonality

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Cyclic

open IntermediateField

variable (k : Type*) [Field k] (n : ℕ)

abbrev RationalField := FractionRing (MvPolynomial (Fin n) k)

noncomputable def coordinate (i : Fin n) : RationalField k n :=
  algebraMap (MvPolynomial (Fin n) k) (RationalField k n) (MvPolynomial.X i)

theorem independentCoordinate : AlgebraicIndependent k (coordinate k n) := by
  let f := IsScalarTower.toAlgHom k (MvPolynomial (Fin n) k) (RationalField k n)
  exact (MvPolynomial.algebraicIndependent_X _ k).map (f := f)
    (IsFractionRing.injective (MvPolynomial (Fin n) k) (RationalField k n)).injOn

theorem coordinateGenerate :
    adjoin k (Set.range (coordinate k n)) = ⊤ := by
  let K := adjoin k (Set.range (coordinate k n))
  let f := algebraMap (MvPolynomial (Fin n) k) (RationalField k n)
  have h (p : MvPolynomial (Fin n) k) : f p ∈ K := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      change f (algebraMap k (MvPolynomial (Fin n) k) a) ∈ K
      rw [← IsScalarTower.algebraMap_apply]
      exact K.algebraMap_mem _
    | add p q hp hq => rw [map_add]; exact K.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      exact K.mul_mem hp (subset_adjoin k _ ⟨i, rfl⟩)
  apply top_unique
  intro z _
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin n) k) z
  exact K.div_mem (h p) (h q)

noncomputable def rotation [NeZero n] : RationalField k n ≃ₐ[k] RationalField k n :=
  IsFractionRing.algEquivOfAlgEquiv (MvPolynomial.renameEquiv k (Equiv.subRight (1 : Fin n)))

theorem rotateCoordinate [NeZero n] (i : Fin n) :
    rotation k n (coordinate k n i) = coordinate k n (i - 1) := by
  unfold rotation coordinate
  rw [IsFractionRing.algEquivOfAlgEquiv_algebraMap,
    MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
  rfl

end NoetherCalogeroMoserAndBrauerObstructions.Cyclic
