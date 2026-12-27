import SerreUniformitySiegelAndNonSplitCartan.SusCRegular

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Cartan

open Matrix
variable {k : Type*} [Field k] {u : k}

theorem fiber_order {G D : Type*} [Group G] [Group D] (f : G →* D)
    (hf : Function.Surjective f) (d : D) :
    Nat.card {x : G // f x = d} = Nat.card f.ker := by
  obtain ⟨a,rfl⟩ := hf d
  let e : {x : G // f x = f a} ≃ f.ker :=
    { toFun := fun x => ⟨x.val * a⁻¹, by simp [MonoidHom.mem_ker, x.property]⟩
      invFun := fun x => ⟨x.val * a, by simp [MonoidHom.mem_ker.mp x.property]⟩
      left_inv := fun x => Subtype.ext (inv_mul_cancel_right _ _)
      right_inv := fun x => Subtype.ext (mul_inv_cancel_right _ _) }
  exact Nat.card_congr e

variable [Finite k] (u : k) [Fact (¬ IsSquare u)]

theorem torus_cyclic : IsCyclic (torus u) := by
  let := Finite.of_equiv (k × k) (QuadraticAlgebra.equivProd u 0).symm
  exact isCyclic_of_surjective (embed u).rangeRestrict (embed u).rangeRestrict_surjective

def restrictedDet : torus u →* kˣ := GeneralLinearGroup.det.comp (torus u).subtype

theorem restrictedDet_onto : Function.Surjective (restrictedDet u) := by
  let := Finite.of_equiv (k × k) (QuadraticAlgebra.equivProd u 0).symm
  intro a
  obtain ⟨z,hz⟩ := FiniteField.unitsMap_norm_surjective k (QuadraticAlgebra k u 0) a
  exact ⟨⟨embed u z, z, rfl⟩, (embed_det z).trans hz⟩

theorem norm_one_cyclic : IsCyclic (restrictedDet u).ker := by
  let := torus_cyclic u
  infer_instance

theorem norm_one_order : Nat.card (restrictedDet u).ker = Nat.card k + 1 := by
  have h := (restrictedDet u).ker.card_mul_index
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (restrictedDet_onto u),
    Subgroup.card_top, Nat.card_units, torus_order] at h
  have hq : 1 < Nat.card k := Finite.one_lt_card
  apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card k - 1 by omega)
  rw [h, Nat.mul_sub, mul_one]
  rw [add_mul, one_mul, sq]; omega

theorem anti_order : Nat.card {z : torus u // restrictedDet u z = -1} = Nat.card k + 1 := by
  rw [fiber_order _ (restrictedDet_onto u), norm_one_order]

end SerreUniformitySiegelAndNonSplitCartan.Cartan
