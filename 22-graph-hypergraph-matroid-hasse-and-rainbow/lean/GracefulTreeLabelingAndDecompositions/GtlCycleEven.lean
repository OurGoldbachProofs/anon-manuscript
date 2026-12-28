import GracefulTreeLabelingAndDecompositions.GtlCycleScheme

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

def cycleEven (q i : ℕ) :=
  if i%2 = 0 then i/2 else 4*q-i/2-(if 2*q < i then 1 else 0)

theorem cycle_four_alpha (q : ℕ) (h : 0 < q) :
    IsAlpha (SimpleGraph.cycleGraph (4*q)) (4*q) (2*q-1) (fun x => cycleEven q x) := by
  refine ⟨cycle_scheme (g := cycleEven q) (s := 2*q) (by omega) (by omega) (by omega)
    ?_ ?_ ?_ ?_, by omega, ?_⟩
  · intro i p
    unfold cycleEven
    split_ifs <;> omega
  · intro i j p r e
    unfold cycleEven at e
    split_ifs at e <;> omega
  · unfold gap cycleEven
    split_ifs <;> omega
  · intro i p
    unfold gap cycleEven
    split_ifs <;> omega
  · intro x y a
    rw [cycle_adj (by omega)] at a
    dsimp only [cycleEven]
    split_ifs <;> omega

end GracefulTreeLabelingAndDecompositions
