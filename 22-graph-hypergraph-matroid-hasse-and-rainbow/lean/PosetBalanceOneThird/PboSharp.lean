import PosetBalanceOneThird.PboTails

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PosetBalanceOneThird


noncomputable section

def sharpA : ℕ → ℝ
  | 0 => 8
  | 1 => 5
  | 2 => 1
  | _ => 0

def sharpB : ℕ → ℝ
  | 0 => 3
  | _ => 0

theorem sharp_rows : shape sharpA sharpB ∧ shape sharpB sharpA := by
  constructor <;> refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals first
    | intro i
      rcases i with _|_|_|i <;> norm_num [atom,sharpA,sharpB]
    | norm_num [atom,sharpA,sharpB]

/-- A histogram obstruction, with no assertion of realizability by a poset.
The masses are (3,4,1) in one direction and (3) in the other. -/
theorem sharp_histogram :
    shape sharpA sharpB ∧ shape sharpB sharpA ∧
    (∀ i, 0 ≤ atom sharpA i ∧ 0 ≤ atom sharpB i ∧
      sharpA (i+3) = 0 ∧ sharpB (i+3) = 0) ∧
    (∑ i ∈ Finset.range 3, sharpA i) - (∑ i ∈ Finset.range 3, sharpB i) =
      sharpA 0 + sharpB 0 ∧
    11 * min (sharpA 0) (sharpB 0) = 3 * (sharpA 0 + sharpB 0) := by
  refine ⟨sharp_rows.1,sharp_rows.2,?_,?_,?_⟩
  · intro i
    rcases i with _|_|_|i <;> norm_num [atom,sharpA,sharpB]
  · norm_num [Finset.sum_range_succ,sharpA,sharpB]
  norm_num [sharpA,sharpB]

end
end PosetBalanceOneThird
