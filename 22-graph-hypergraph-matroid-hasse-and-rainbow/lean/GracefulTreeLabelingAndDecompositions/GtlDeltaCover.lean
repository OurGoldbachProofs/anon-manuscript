import GracefulTreeLabelingAndDecompositions.GtlDeltaGrid

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
variable {m n : ℕ} {f : V → ℕ} {g : W → ℕ} {c : W → Fin 2}

theorem grid_internal (a : IsGraceful H n g) (c : H.Coloring (Fin 2)) {q r : ℕ}
    (p : q ≤ m) (b : 0 < r) (t : r < n+1) :
    ∃ i x y, i ≤ m ∧ H.Adj x y ∧
      gap (grid m n c g i x) (grid m n c g i y) = q*(n+1)+r := by
  obtain ⟨i,l,h,u,v,s⟩ := mirror_difference p b t
  obtain ⟨x,y,e,w⟩ := a.oriented u (Nat.le_of_lt_succ v)
  have neq := c.valid e
  by_cases z : c x = 0
  · have k : c y ≠ 0 := fun r => neq (z.trans r.symm)
    refine ⟨i,x,y,h,e,?_⟩
    simpa only [grid,row,z,k,↓reduceIte] using s _ _ w
  · have k : c y = 0 := by omega
    refine ⟨m-i,x,y,by omega,e,?_⟩
    simpa only [grid,row,z,k,↓reduceIte,Nat.sub_sub_self h] using s _ _ w

theorem delta_color (t : H.IsTree) : Nonempty (H.Coloring (Fin 2)) := t.isBipartite

end GracefulTreeLabelingAndDecompositions
