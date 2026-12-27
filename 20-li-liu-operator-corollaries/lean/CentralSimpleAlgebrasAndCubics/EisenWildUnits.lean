import CentralSimpleAlgebrasAndCubics.EisenWildRay

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Eisen

/-! The character descends to the group of units of the residue ring.
Its kernel consists exactly of norm residues. We normalize the isomorphism
with the cyclic group of order three by sending the residue of `w` to one. -/

namespace Wild

abbrev Residues := E ⧸ Ideal.span {(9 : E)}

noncomputable def representative (u : Residuesˣ) : E :=
  (Ideal.Quotient.mk_surjective (u : Residues)).choose

lemma representative_spec (u : Residuesˣ) : ninth (representative u) = u :=
  (Ideal.Quotient.mk_surjective (u : Residues)).choose_spec

lemma representative_unit (u : Residuesˣ) : ramified (representative u) ≠ 0 := by
  have e : ninth (representative u * representative u⁻¹) = ninth 1 := by
    rw [map_mul,representative_spec,representative_spec,u.mul_inv,map_one]
  have h := ramified_congr e
  rw [map_mul,map_one] at h
  exact left_ne_zero_of_mul (h.trans_ne one_ne_zero)

noncomputable def normResidue : Residuesˣ →* Multiplicative (ZMod 3) where
  toFun u := Multiplicative.ofAdd (character (representative u))
  map_one' := by
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd (0 : ZMod 3)
    apply congrArg Multiplicative.ofAdd
    rw [character_congr (show ninth (representative 1) = ninth 1 by rw [representative_spec,map_one]; rfl)]
    decide
  map_mul' u v := by
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd
      (character (representative u) + character (representative v))
    apply congrArg Multiplicative.ofAdd
    rw [← character_mul (representative_unit u) (representative_unit v)]
    apply character_congr
    rw [representative_spec,map_mul,representative_spec,representative_spec]
    rfl

lemma normResidue_val (u : Residuesˣ) (x : E) (h : ninth x = u) :
    (normResidue u).toAdd = character x :=
  character_congr ((representative_spec u).trans h.symm)

theorem normResidue_surjective : Function.Surjective normResidue := by
  intro i
  let j := i.toAdd.val
  let u := Units.mkOfMulEqOne (ninth (w^j)) (ninth (w^(2*j))) (by
    rw [← map_mul,mul_comm,cancelTwice,map_one])
  refine ⟨u,Multiplicative.toAdd.injective ?_⟩
  rw [normResidue_val u (w^j) rfl,character_w_pow]
  exact ZMod.natCast_zmod_val _

theorem normResidue_kernel (u : Residuesˣ) :
    u ∈ normResidue.ker ↔ ∃ a b c : E, (u : Residues) = ninth (N a b c) := by
  change Multiplicative.ofAdd (character (representative u)) = Multiplicative.ofAdd
    (0 : ZMod 3) ↔ _
  rw [Multiplicative.ofAdd.injective.eq_iff,kernel _ (representative_unit _),representative_spec]

noncomputable def normQuotient : Residuesˣ ⧸ normResidue.ker ≃* Multiplicative (ZMod 3) :=
  QuotientGroup.quotientKerEquivOfSurjective normResidue normResidue_surjective

end Wild

end Eisen
end CentralSimpleAlgebrasAndCubics
