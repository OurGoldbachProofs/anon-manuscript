import NoetherCalogeroMoserAndBrauerObstructions.NcmPrimeTransport
import NoetherCalogeroMoserAndBrauerObstructions.NcmDivisorKernel
import NoetherCalogeroMoserAndBrauerObstructions.NcmFWeightAction
import NoetherCalogeroMoserAndBrauerObstructions.NcmBWallFixed

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

namespace Cyclic
noncomputable section
open MvPolynomial
variable (L : Type*) [Field L] [Algebra ℚ L] [IsCyclotomicExtension {8} ℚ L]

abbrev DivIndex (L : Type*) [Field L] := PrimeLabel (MvPolynomial (Fin 8) L)

def polynomialGalois (g : (ZMod 8)ˣ) : MvPolynomial (Fin 8) L ≃+* MvPolynomial (Fin 8) L :=
  (MvPolynomial.mapAlgEquiv (Fin 8) (γ L g)).toRingEquiv

def rotationLabels : DivIndex L ≃ DivIndex L :=
  labelEquiv (renameEquiv L (Equiv.subRight (1 : Fin 8))).toRingEquiv

theorem polynomialGalois_apply (g : (ZMod 8)ˣ) (p : MvPolynomial (Fin 8) L) :
    polynomialGalois L g p = MvPolynomial.map (γ L g).toRingEquiv.toRingHom p := rfl

@[instance_reducible] def primeGalois : MulAction (ZMod 8)ˣ (DivIndex L) where
  smul g := labelEquiv (polynomialGalois L g)
  one_smul i := by
    obtain ⟨p,h,rfl⟩ := label_exists i
    apply Subtype.ext
    change Associates.mk (polynomialGalois L 1 p) = Associates.mk p
    rw [polynomialGalois_apply, map_one]
    exact congrArg Associates.mk (MvPolynomial.map_id p)
  mul_smul g h i := by
    obtain ⟨p,hp,rfl⟩ := label_exists i
    apply Subtype.ext
    change Associates.mk (polynomialGalois L (g*h) p) =
      Associates.mk (polynomialGalois L g (polynomialGalois L h p))
    simp only [polynomialGalois_apply, map_mul, MvPolynomial.map_map]
    rfl

attribute [local instance] primeGalois Finsupp.comapSMul Finsupp.comapMulAction
  Finsupp.comapDistribMulAction

theorem prime_actions_commute (g : (ZMod 8)ˣ) (i : DivIndex L) :
    rotationLabels L (g • i) = g • rotationLabels L i := by
  obtain ⟨p,hp,rfl⟩ := label_exists i
  apply Subtype.ext
  change Associates.mk (rename (⇑(Equiv.subRight (1 : Fin 8))) (polynomialGalois L g p)) =
    Associates.mk (polynomialGalois L g (rename (⇑(Equiv.subRight (1 : Fin 8))) p))
  rw [polynomialGalois_apply, polynomialGalois_apply, MvPolynomial.map_rename]

theorem galois_divisors (g : (ZMod 8)ˣ) (x : RationalField L 8) (hx : x ≠ 0) :
    divisors (coeffAct L (γ L g) x) = g • divisors x := by
  ext i
  obtain ⟨j,rfl⟩ := (labelEquiv (polynomialGalois L g)).surjective i
  change _ = (g • divisors x) (g • j)
  rw [Finsupp.comapSMul_apply, inv_smul_smul]
  exact fractionDiv_map (polynomialGalois L g) (coeffAct L (γ L g)).toRingEquiv
    (coeffAct_poly L (γ L g)) hx j

omit [Algebra ℚ L] [IsCyclotomicExtension {8} ℚ L] in
theorem divisors_semi (x : RationalField L 8) (hx : x ≠ 0) :
    divisors x ∈ wangFixed (rotationLabels L) ↔ Semi L x := by
  let f := (renameEquiv L (Equiv.subRight (1 : Fin 8))).toRingEquiv
  have hf (p : MvPolynomial (Fin 8) L) :
      rotation L 8 (algebraMap _ (RationalField L 8) p) = algebraMap _ (RationalField L 8) (f p) :=
    IsFractionRing.algEquivOfAlgEquiv_algebraMap (renameEquiv L (Equiv.subRight (1 : Fin 8))) p
  have hr (i : DivIndex L) :
      divisors (rotation L 8 x) (rotationLabels L i) = divisors x i :=
    fractionDiv_map f (rotation L 8).toRingEquiv hf hx i
  rw [Semi, and_iff_right hx, ← divisors_eq_iff ((map_ne_zero_iff _ (rotation L 8).injective).mpr hx) hx]
  constructor
  · intro he
    ext i
    obtain ⟨j,rfl⟩ := (rotationLabels L).surjective i
    exact (hr j).trans (he j).symm
  · intro he i
    have t := hr i
    rw [he] at t
    exact t

end
end Cyclic

end NoetherCalogeroMoserAndBrauerObstructions
