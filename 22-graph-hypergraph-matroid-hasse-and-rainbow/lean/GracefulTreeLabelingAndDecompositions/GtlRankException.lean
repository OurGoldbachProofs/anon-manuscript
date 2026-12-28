import GracefulTreeLabelingAndDecompositions.GtlRankAlpha
import GracefulTreeLabelingAndDecompositions.GtlSmallCertificate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

-- The second prefix choice needs a separate eight-edge path.
def interiorEight (i : Fin 9) := match i.val with
  | 0 => 7
  | 1 => 2
  | 2 => 6
  | 3 => 0
  | 4 => 8
  | 5 => 1
  | 6 => 4
  | 7 => 3
  | _ => 5

set_option synthInstance.maxSize 2048 in
theorem eight_alpha : IsAlpha (SimpleGraph.pathGraph 9) 8 3 interiorEight := by
  refine ⟨?_,by decide,?_⟩
  · apply graceful_of_finite <;> decide +kernel
  · change ∀ x y : Fin 9, (SimpleGraph.pathGraph 9).Adj x y →
      (interiorEight x ≤ 3 ∧ 3 < interiorEight y) ∨
      (interiorEight y ≤ 3 ∧ 3 < interiorEight x)
    decide +kernel

end GracefulTreeLabelingAndDecompositions
