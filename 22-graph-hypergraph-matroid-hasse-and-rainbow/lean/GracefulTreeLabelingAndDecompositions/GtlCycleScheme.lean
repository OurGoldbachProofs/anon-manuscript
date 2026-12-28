import GracefulTreeLabelingAndDecompositions.GtlCycleEdges

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {m : ℕ} {g : ℕ → ℕ}

theorem cycle_cover {s : ℕ} (p : 3 ≤ m) (c : 0 < s) (b : s ≤ m)
    (wrap : gap (g 0) (g (m-1)) = s)
    (step : ∀ i, i+1 < m → gap (g i) (g (i+1)) = if s < m-i then m-i else m-i-1) :
    Covers (SimpleGraph.cycleGraph m) m (fun x => g x) := by
  intro d a e
  by_cases h : d = s
  · exact ⟨⟨0,by omega⟩,⟨m-1,by omega⟩,(cycle_adj p).mpr (by dsimp; omega),wrap.trans h.symm⟩
  let i := if d < s then m-d-1 else m-d
  have t : i+1 < m := by unfold i; split <;> omega
  refine ⟨⟨i,by omega⟩,⟨i+1,t⟩,(cycle_adj p).mpr (Or.inl rfl),(step i t).trans ?_⟩
  unfold i
  split_ifs <;> omega

theorem cycle_scheme {s : ℕ} (p : 3 ≤ m) (c : 0 < s) (b : s ≤ m)
    (bound : ∀ i, i < m → g i ≤ m)
    (inj : ∀ i j, i < m → j < m → g i = g j → i = j)
    (wrap : gap (g 0) (g (m-1)) = s)
    (step : ∀ i, i+1 < m → gap (g i) (g (i+1)) = if s < m-i then m-i else m-i-1) :
    IsGraceful (SimpleGraph.cycleGraph m) m (fun x => g x) :=
  graceful_of_cover (cycle_edges p) (fun x => bound _ x.isLt)
    (fun {x y} h => Fin.ext (inj _ _ x.isLt y.isLt h)) (cycle_cover p c b wrap step)

end GracefulTreeLabelingAndDecompositions
