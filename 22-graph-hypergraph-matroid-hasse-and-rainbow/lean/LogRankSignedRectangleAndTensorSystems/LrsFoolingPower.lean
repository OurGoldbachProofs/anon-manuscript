import LogRankSignedRectangleAndTensorSystems.LrsCover
import LogRankSignedRectangleAndTensorSystems.LrsSPower

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y I : Type} {M : Matrix X Y ℝ} {x : I → X} {y : I → Y}

theorem fooling_power (h : Fooling M x y) (k : ℕ) :
    Fooling (tensorPower M k) (fun u : Fin k → I => x ∘ u) (fun u => y ∘ u) := by
  constructor
  · intro u
    simp [tensorPower, h.1]
  · intro u v ne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    rcases h.2 _ _ hi with e|e
    · left
      exact Finset.prod_eq_zero (Finset.mem_univ i) e
    · right
      exact Finset.prod_eq_zero (Finset.mem_univ i) e

theorem fooling_power_bound [Fintype I] [Fintype X]
    (h : Binary M) (hf : Fooling M x y) (k : ℕ) :
    Fintype.card I ^ k ≤ nrr (tensorPower M k) := by
  simpa using fooling_nrr (binary_power h k) (fooling_power hf k)

theorem tight_diagonal [Fintype X] {T : Matrix X X ℝ} (h : Binary T) (hf : Fooling T id id)
    (k : ℕ) : nrr (tensorPower T k) = Fintype.card X ^ k := by
  apply le_antisymm _ (fooling_power_bound h hf k)
  simpa using nrr_le (sumTiles_rows (binary_power h k))

end LogRankSignedRectangleAndTensorSystems
