import ZariskiCancellationCharZeroDimThree.ZczAAffineFiber
import ZariskiCancellationCharZeroDimThree.ZczACubicBinary
import ZariskiCancellationCharZeroDimThree.ZczATwoVariables
import ZariskiCancellationCharZeroDimThree.ZczCGeometry
import ZariskiCancellationCharZeroDimThree.ZczCPrincipal
import ZariskiCancellationCharZeroDimThree.ZczDCylinderAction
import ZariskiCancellationCharZeroDimThree.ZczECorrespondence
import ZariskiCancellationCharZeroDimThree.ZczGCharacteristicWall
import ZariskiCancellationCharZeroDimThree.ZczKDerksen
import ZariskiCancellationCharZeroDimThree.ZczKInvariant
import ZariskiCancellationCharZeroDimThree.ZczLFilteredRigidity
import ZariskiCancellationCharZeroDimThree.ZczLJointWall
import ZariskiCancellationCharZeroDimThree.ZczLSlice
import ZariskiCancellationCharZeroDimThree.ZczMNoCylinder
import ZariskiCancellationCharZeroDimThree.ZczQGupta
import ZariskiCancellationCharZeroDimThree.ZczRCubicWall
import ZariskiCancellationCharZeroDimThree.ZczRShear
import ZariskiCancellationCharZeroDimThree.ZczWRussell

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

/-- The dimension-three question with its base field fixed. -/
def CancellationThree (k : Type) [Field k] : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra k A],
    Nonempty (Polynomial A ≃ₐ[k] MvPolynomial (Fin 4) k) →
    Nonempty (A ≃ₐ[k] MvPolynomial (Fin 3) k)

/-- Testing just the possibility of putting the line parameter in a binary
subring is equivalent to the full cancellation statement. -/
theorem cancellation_iff_binary (k : Type) [Field k] :
    CancellationThree k ↔
    ∀ (A : Type) [CommRing A] [Algebra k A]
      (e : Polynomial A ≃ₐ[k] MvPolynomial (Fin 4) k),
      ∃ (u : MvPolynomial (Fin 4) k ≃ₐ[k] MvPolynomial (Fin 2) (MvPolynomial (Fin 2) k))
        (f : MvPolynomial (Fin 2) k), u (e Polynomial.X) = MvPolynomial.C f := by
  constructor
  · intro hc A _ _ e
    obtain ⟨F,hF⟩ := (aeh_coordinate_iff (n := 3) e).mp (hc A ⟨e⟩)
    let j : Fin 4 ≃ Fin 2 ⊕ Fin 2 := (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin (2+2)).symm.trans (Equiv.sumComm _ _)
    refine ⟨(F.trans (MvPolynomial.renameEquiv k j)).trans
      (MvPolynomial.sumAlgEquiv k (Fin 2) (Fin 2)), MvPolynomial.X 0, ?_⟩
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, hF,
      MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    exact MvPolynomial.sumAlgEquiv_X_inr k (Fin 2) (Fin 2) 0
  · rintro h A _ _ ⟨e⟩
    obtain ⟨u,f,hf⟩ := h A e
    exact aeh_two_variables e u f hf

/-- The two ordinary invariants agree with affine space on the Russell cylinder. -/
theorem cubic_cylinder_invariants (k : Type) [Field k] [CharZero k] :
    ML k (Cubic.A k) = ⊥ ∧ DK k (Cubic.A k) = ⊤ :=
  ⟨Cubic.cylinder_ML, Cubic.cylinder_DK k⟩


/-- The fieldwise universal statement fails in characteristic two. -/
theorem cancellation_fails_two (k : Type) [Field k] [CharP k 2] : ¬ CancellationThree k :=
  fun hc => (Asanuma.gupta_counterexample k).2 (hc _ (Asanuma.gupta_counterexample k).1)

/-- An affine-space chart for this cylinder would refute cancellation. -/
theorem russell_test (k : Type) [Field k] [CharZero k]
    (h : Nonempty (Cubic.A k ≃ₐ[k] MvPolynomial (Fin 4) k)) : ¬ CancellationThree k :=
  fun hc => Rees.russell_nonpolynomial k (hc (Cubic.Three k) h)

end ZariskiCancellationCharZeroDimThree
