import LabuteMildnessAndTameGaloisSystems.LmtNormOperator

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {G : Type} [Group G]

def half (c : G) (a : BinaryRing G) : BinaryRing G := by
  classical
  exact MonoidAlgebra.coeffEquiv.symm (a.coeff.filter fun g => WellOrderingRel g (c⁻¹*g))

theorem half_zero (c : G) : half c 0 = 0 := by
  classical
  apply MonoidAlgebra.coeff_injective
  ext g
  simp [half,MonoidAlgebra.coeffEquiv,Finsupp.filter_apply]

theorem orbit_norm {c : G} (hc : c*c=1) (hne : c ≠ 1)
    {a : BinaryRing G} (ha : basisElt c * a = a) :
    half c a + basisElt c * half c a = a := by
  classical
  apply MonoidAlgebra.coeff_injective
  ext g
  have h : c⁻¹ * (c⁻¹ * g) = g := by rw [← mul_assoc,← mul_inv_rev,hc,inv_one,one_mul]
  have ne : g ≠ c⁻¹ * g := by
    intro e
    have t : 1 * g = c⁻¹ * g := (one_mul _).trans e
    exact hne (inv_eq_one.mp (mul_right_cancel t).symm)
  have eq := congrArg (fun x : BinaryRing G => x.coeff g) ha
  simp only [basisElt, MonoidAlgebra.coeff_single_mul_apply, one_mul] at eq
  have alt : WellOrderingRel (c⁻¹*g) g ↔ ¬ WellOrderingRel g (c⁻¹*g) := by
    constructor
    · exact fun a b => asymm a b
    · exact fun t => ((trichotomous_of WellOrderingRel g (c⁻¹*g)).resolve_left t).resolve_left ne
  simp only [basisElt,MonoidAlgebra.coeff_add,Finsupp.add_apply,
    MonoidAlgebra.coeff_single_mul_apply,one_mul]
  change (a.coeff.filter fun k => WellOrderingRel k (c⁻¹*k)) g +
    (a.coeff.filter fun k => WellOrderingRel k (c⁻¹*k)) (c⁻¹*g) = _
  rw [Finsupp.filter_apply,Finsupp.filter_apply,h,eq]
  by_cases t : WellOrderingRel g (c⁻¹*g) <;> simp [alt,t]

end LabuteMildnessAndTameGaloisSystems

end
