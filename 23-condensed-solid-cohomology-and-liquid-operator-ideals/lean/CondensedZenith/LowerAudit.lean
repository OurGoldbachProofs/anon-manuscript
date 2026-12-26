import CondensedZenith.LowerPoly
import CondensedZenith.LowerSimplex
import CondensedZenith.LowerInteger
import CondensedZenith.LowerRay
import CondensedZenith.LowerExact

/-! From local finite checks on an integer-labelled tree to an operator estimate. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedZenith.Anisotropic
open CondensedFrontier.Lower
open CondensedApex.Half
open Finset
open scoped Classical

inductive DataTree where
  | leaf
  | add (a : Form) (child : DataTree)
  | fork (g : Gate) (west east : DataTree)

def interpret : DataTree → Tree
  | .leaf => .leaf
  | .add a child => .add (translated a) (interpret child)
  | .fork g west east => .fork g (interpret west) (interpret east)

def initial : Poly := update ⟨simplex,initialRays⟩ totalPlane

lemma initialExact : represents initial (slice startPlanes) := by
  rw [initial,startSlice]
  exact updateSpec ⟨simplexBounded,fun _ => Iff.rfl,raysExact⟩ _

def audit (R : Region) (s : Poly) : DataTree → Prop
  | .leaf => ∀ z ∈ s.rays, checkedRay z
  | .add a child => codeTests R a ∧ audit R (update s (projectPlane (cut (translated a)))) child
  | .fork g west east => audit (restrict R g true) s west ∧ audit (restrict R g false) s east

theorem auditSound {R : Region} {s : Poly} {P : Finset Plane} {t : DataTree}
    (hr : restrictedCodes R) (hs : startPlanes ⊆ P) (hp : represents s (slice P))
    (h : audit R s t) : inspect floorPrice R P (interpret t) := by
  induction t generalizing R P s with
  | leaf =>
    rw [interpret,inspect]
    rw [audit] at h
    exact finitePrice hs hp.1 hp.2.1
      (fun z hv => digitsSound (h z ((hp.2.2 z).mpr hv)))
  | add a child ih =>
    rw [interpret,inspect]
    rw [audit] at h
    refine ⟨integerCut hr h.1,ih hr (hs.trans (subset_insert _ _)) ?_ h.2⟩
    rw [projectInsert]
    exact updateSpec hp _
  | fork g west east ih ik =>
    rw [interpret,inspect]
    rw [audit] at h
    exact ⟨ih (branchCodes hr g true) hs hp h.1,ik (branchCodes hr g false) hs hp h.2⟩

theorem audited {t : DataTree} (h : audit whole initial t) : approved (interpret t) :=
  auditSound wholeCodes (Finset.Subset.refl _) initialExact h

/-- This theorem needs a passing instance of the finite audit. -/
theorem fromAudit {t : DataTree} (h : audit whole initial t) :
    CondensedDeep.Exceeds (103403125/10^8) ∧
    103403125/10^8 < quotient indices pattern rad rad ∧
    quotient indices pattern rad rad < 103403126/10^8 :=
  ⟨operatorFromTree (audited h),ratioWindow (audited h)⟩

end CondensedZenith.Anisotropic
