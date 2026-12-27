import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Symplectic
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Factor out the whole radical. In symplectic reduction V is already the orthogonal space. -/
def reducedPair (B : LinearMap.BilinForm R V) (ha : B.IsAlt) :
    LinearMap.BilinForm R (V ⧸ LinearMap.ker B) :=
  let L := (LinearMap.ker B).liftQ B le_rfl
  (LinearMap.ker B).liftQ L.flip (by
    intro x hx
    rw [LinearMap.mem_ker]
    apply LinearMap.ext
    intro y
    refine Submodule.Quotient.induction_on _ y ?_
    intro z
    change B z x = 0
    apply ha.isRefl
    rw [LinearMap.mem_ker] at hx
    rw [hx]
    rfl) |>.flip

theorem reducedPairMk (B : LinearMap.BilinForm R V) (ha : B.IsAlt) (x y : V) :
    reducedPair B ha (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = B x y := rfl

theorem reducedAlt (B : LinearMap.BilinForm R V) (ha : B.IsAlt) :
    (reducedPair B ha).IsAlt := by
  intro x
  exact Submodule.Quotient.induction_on _ x (fun z => ha z)

theorem reducedPerfect (B : LinearMap.BilinForm R V) (ha : B.IsAlt) :
    (reducedPair B ha).Nondegenerate := by
  constructor
  · intro x
    refine Submodule.Quotient.induction_on _ x ?_
    intro z hz
    rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
    apply LinearMap.ext
    intro y
    exact hz (Submodule.Quotient.mk y)
  · intro x
    refine Submodule.Quotient.induction_on _ x ?_
    intro z hz
    rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
    apply LinearMap.ext
    intro y
    exact ha.isRefl _ _ (hz (Submodule.Quotient.mk y))

end SerreUniformitySiegelAndNonSplitCartan.Symplectic
