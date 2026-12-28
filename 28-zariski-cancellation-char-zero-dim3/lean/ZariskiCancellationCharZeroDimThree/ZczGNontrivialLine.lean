import ZariskiCancellationCharZeroDimThree.ZczGNoncoordinate
import ZariskiCancellationCharZeroDimThree.ZczGPlane

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable (k : Type) [Field k] [CharP k 2]

/-- The line criterion and the coordinate criterion separate in characteristic two. -/
theorem gupta_nontrivial_line :
    Nonempty (Charts.Hyp (guptaPlane k) ≃ₐ[k] Polynomial k) ∧
      ∀ (F : MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k) (i : Fin 2),
        F (guptaPlane k) ≠ MvPolynomial.X i := by
  refine ⟨⟨guptaPlaneEquiv k⟩, fun F i => ?_⟩
  exact gupta_not_stably_coordinate (p := 2) (s := 3) (by decide) (by decide)
    (MvPolynomial.X 0) (MvPolynomial.X 1) F i

end ZariskiCancellationCharZeroDimThree
