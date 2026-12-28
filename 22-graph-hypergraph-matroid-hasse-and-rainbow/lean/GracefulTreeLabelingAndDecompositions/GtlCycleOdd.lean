import GracefulTreeLabelingAndDecompositions.GtlCycleScheme

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

def cycleOdd (q i : ℕ) :=
  if i%2 = 0 then i/2+(if 2*q+1 < i then 1 else 0) else 4*q+3-i/2

theorem cycle_three_mod (q : ℕ) :
    IsGraceful (SimpleGraph.cycleGraph (4*q+3)) (4*q+3) (fun x => cycleOdd q x) := by
  apply cycle_scheme (g := cycleOdd q) (s := 2*q+2) (by omega) (by omega) (by omega)
  · intro i p
    unfold cycleOdd
    split_ifs <;> omega
  · intro i j p r e
    unfold cycleOdd at e
    split_ifs at e <;> omega
  · unfold gap cycleOdd
    split_ifs <;> omega
  · intro i p
    unfold gap cycleOdd
    split_ifs <;> omega

end GracefulTreeLabelingAndDecompositions
