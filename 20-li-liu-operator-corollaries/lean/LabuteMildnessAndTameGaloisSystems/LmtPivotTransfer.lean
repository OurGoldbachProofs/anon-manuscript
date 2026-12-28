import LabuteMildnessAndTameGaloisSystems.LmtMinorDetection
import LabuteMildnessAndTameGaloisSystems.LmtMinorSolve
import LabuteMildnessAndTameGaloisSystems.LmtPivotCost

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {I σ F K : Type} [Finite σ] [Field F] [Fintype F] [Field K]
variable [Fintype I] [DecidableEq I]

theorem specialize_matrix (M : Matrix I I (MvPolynomial σ F)) (e : F →+* K) (t : σ → K)
    (ht : ((MvPolynomial.eval₂Hom e t).mapMatrix M).det ≠ 0)
    (hd : ∀ i, M.det.degreeOf i < Fintype.card F) :
    ∃ a : σ → F, ((MvPolynomial.eval a).mapMatrix M).det ≠ 0 := by
  rw [← RingHom.map_det] at ht
  obtain ⟨v,hv⟩ := descend_minor M.det e t ht hd
  exact ⟨v,by rwa [← RingHom.map_det]⟩

theorem uniform_pivot (M : Matrix I I (MvPolynomial σ F)) (e : F →+* K) (t : σ → K)
    (ht : ((MvPolynomial.eval₂Hom e t).mapMatrix M).det ≠ 0)
    (hd : ∀ i, M.det.degreeOf i < Fintype.card F) :
    ∃ a : σ → F, ∀ b : I → F, ∃! x, b + ((MvPolynomial.eval a).mapMatrix M).mulVec x = 0 := by
  obtain ⟨a,ha⟩ := specialize_matrix M e t ht hd
  exact ⟨a,eliminate_error _ ha⟩

end LabuteMildnessAndTameGaloisSystems

end
