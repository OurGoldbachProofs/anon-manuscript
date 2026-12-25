import CondensedDeepExt.TensorLocal
import CondensedDeepExt.HomComplex
import CondensedDeepExt.CrtLocalColimit

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory CategoryTheory.Pretriangulated
open DerivedCondensed.Light SolidDerivedAPI
open LiquidNullSequence CondensedDeep
namespace CondensedDeepExt.Solid
local notation "A" => LightCondAb
local notation "D" => DerivedCategory A
local notation "Z" => (𝟙_ LightCondAb)
variable [HasDerivedCategory LightCondAb]

omit [HasDerivedCategory LightCondAb] in
theorem adele_solid : IsLightSolid FiniteAdeles :=
  (isLightSolid_shortExact_two_of_three _ adele_exact_q).1
    (disc_solid ℚ) (circle_solid factorial_lower)

omit [HasDerivedCategory LightCondAb] in
theorem field_solid (p : ℕ) (hp : 2 ≤ p) : IsLightSolid (LocalField p) :=
  (isLightSolid_shortExact_two_of_three _ (local_exact_l hp)).1
    (disc_solid _) (circle_solid (w := fixedBase p) (fun _ => hp))

def adeleQuotientEnd : ℚ ≃+* End (cokernel adeleFromQ) :=
  rationalRingOfAdd ((End.addEquiv.trans
    (transportHom quotientAsCokernel.symm quotientAsCokernel.symm)).trans
    (quotientHom factorial_lower))

abbrev C (X : A) (h : IsLightSolid X) := heart X h

def asHeart {X Y W : A} (hx : IsLightSolid X) (hy : IsLightSolid Y)
    (hw : IsLightSolid W) (e : D₀ X ⊗ D₀ Y ≅ D₀ W) :
    C X hx ⊗ C Y hy ≅ C W hw :=
  ((reflectIso _ hx).symm ⊗ᵢ (reflectIso _ hy).symm) ≪≫ e ≪≫ reflectIso _ hw

def asShift {X : A} (hx : IsLightSolid X) (e : D₀ X ⊗ D₀ X ≅ (D₀ X)⟦(1 : ℤ)⟧) :
    C X hx ⊗ C X hx ≅ (C X hx)⟦(1 : ℤ)⟧ :=
  ((reflectIso _ hx).symm ⊗ᵢ (reflectIso _ hx).symm) ≪≫ e ≪≫
    (shiftFunctor DSolid (1 : ℤ)).mapIso (reflectIso _ hx)

abbrev Hp {p : ℕ} (h : Nat.Prime p) :=
  C (Adic p) (completion_solid (w := fixedBase p) (fun _ => h.two_le))
abbrev Kp {p : ℕ} (h : Nat.Prime p) := C (LocalField p) (field_solid p h.two_le)
abbrev H := C ProfiniteIntegers (completion_solid factorial_lower)
abbrev F := C FiniteAdeles adele_solid
abbrev RatObj := C (disc ℚ) (disc_solid ℚ)
abbrev S := C AdelicQuotient (circle_solid factorial_lower)
abbrev B := C (cokernel adeleFromQ)
  (isLightSolid_of_iso (circle_solid factorial_lower) quotientAsCokernel)

theorem global_table :
    Nonempty (H ⊗ H ≅ H) ∧ Nonempty (H ⊗ RatObj ≅ F) ∧ Nonempty (F ⊗ F ≅ F) ∧
    Nonempty (S ⊗ S ≅ S⟦(1 : ℤ)⟧) ∧ Nonempty (B ⊗ B ≅ B⟦(1 : ℤ)⟧) :=
  ⟨⟨asHeart _ _ _ prodSquare⟩, ⟨asHeart _ _ _ rationalCompletion⟩,
    ⟨asHeart _ _ _ adeleSquare⟩, ⟨asShift _ solenoidSquare⟩, ⟨asShift _ adeleQuotientSquare⟩⟩

theorem local_table {p : ℕ} (hp : Nat.Prime p) :
    Nonempty (Hp hp ⊗ Hp hp ≅ Hp hp) ∧ Nonempty (Hp hp ⊗ RatObj ≅ Kp hp) :=
  ⟨⟨asHeart _ _ _ (adicSquare hp.two_le)⟩, ⟨asHeart _ _ _ (adicRational hp)⟩⟩

theorem cross_table {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ≠ q) :
    IsZero (Hp hp ⊗ Hp hq) ∧ IsZero (Kp hp ⊗ Kp hq) :=
  ⟨(distinctPrimes hp hq h).of_iso ((reflectIso _ _).symm ⊗ᵢ (reflectIso _ _).symm),
    (localDisjoint hp hq h).of_iso ((reflectIso _ _).symm ⊗ᵢ (reflectIso _ _).symm)⟩

end CondensedDeepExt.Solid
