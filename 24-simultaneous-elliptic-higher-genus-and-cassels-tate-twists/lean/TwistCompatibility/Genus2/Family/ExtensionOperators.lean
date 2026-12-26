import TwistCompatibility.Genus2.Family.ExtensionBackgrounds
import TwistCompatibility.Genus2.Family.PencilBlocks

noncomputable section
namespace TwistCompatibility.Genus2.Curves.Extension.Weil

open Pencil

/-- The four encoded operators are I, J, a single swap and two swaps. -/
theorem matrices :
    operator identity = 1 ∧
    operator alternating = !![0,1,1,1;1,0,1,1;1,1,0,1;1,1,1,0] ∧
    operator onePair = !![0,1,0,0;1,0,0,0;0,0,1,0;0,0,0,1] ∧
    operator twoPairs = !![0,1,0,0;1,0,0,0;0,0,0,1;0,0,1,0] := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals ext i j; fin_cases i <;> fin_cases j <;> decide +kernel

theorem self_adjoint {d : List ℕ} (hd : d ∈ deltas) :
    (operator alternating * operator d).IsSymm ∧
    operator (d.map weil) = operator alternating * operator d ∧
    operator (nil d) = 1 + operator d ∧
    operator (nil d) ^ 2 = 0 := by
  have hm : operator (d.map weil) = operator alternating * operator d ∧
      operator (nil d) = 1 + operator d ∧
      operator (nil d) ^ 2 = 0 := by
    simp only [deltas,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl
    all_goals refine ⟨?_,?_,?_⟩
    all_goals
      ext i j
      simp only [sq,Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,Finset.univ_eq_empty,
        Finset.sum_empty,add_zero]
      fin_cases i <;> fin_cases j <;> decide +kernel
  refine ⟨?_,hm⟩
  rw [←hm.1]
  have h := List.all_eq_true.mp four_deltas.1 d hd
  simp only [duality,Bool.and_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq] at h
  apply Matrix.IsSymm.ext
  intro i j
  change bits 4 (d.map weil)[i.val]! j = bits 4 (d.map weil)[j.val]! i
  rw [bits,bits,h.2 _ i.isLt _ j.isLt]

end TwistCompatibility.Genus2.Curves.Extension.Weil
