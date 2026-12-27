import Mathlib.Algebra.Group.Torsion
import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdUnique
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Localization.FractionRing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

theorem abelianOrder (A : Type*) [AddCommGroup A] [IsAddTorsionFree A] : TwoUniqueSums A := by
  let : HasUniqueDiv A := IsAddTorsionFree.hasUniqueDiv
  let S := nonZeroDivisors ℤ
  let : Module ℚ (LocalizedModule S A) := LocalizedModule.moduleOfIsLocalization
  let f := LocalizedModule.mkLinearMap S A
  have hi : Function.Injective f := by
    intro x y h
    obtain ⟨c,hc⟩ := (LocalizedModule.mk_eq.mp (show LocalizedModule.mk x (1 : S) = LocalizedModule.mk y (1 : S) from h))
    apply (IsSMulRegular.of_ne_zero (M := A) (nonZeroDivisors.ne_zero c.property))
    simpa [Submonoid.smul_def] using hc
  exact TwoUniqueSums.of_injective_addHom f.toAddMonoidHom.toAddHom hi inferInstance

theorem abelianTUP (G : Type*) [CommGroup G] [IsMulTorsionFree G] : TwoUniqueProds G := by
  let := abelianOrder (Additive G)
  exact (inferInstance : TwoUniqueProds (Multiplicative (Additive G)))

theorem abelianDomain (R G : Type*) [CommGroup G] [IsMulTorsionFree G]
    [Semiring R] [NoZeroDivisors R] : NoZeroDivisors (MonoidAlgebra R G) := by
  let := abelianTUP G
  exact domainUP

theorem abelianUnits {R G : Type*} [CommGroup G] [IsMulTorsionFree G]
    [Semiring R] [NoZeroDivisors R] [Nontrivial R] {u v : MonoidAlgebra R G} (h : u*v=1) :
    ∃ a : G, ∃ r : R, r ≠ 0 ∧ u = MonoidAlgebra.single a r := by
  let := abelianTUP G
  exact unitTUP h

end KaplanskyCharZeroAndTorsionFreeGroupRings
