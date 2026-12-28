import GracefulTreeLabelingAndDecompositions.GtlLeaf

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} {G : SimpleGraph V} {m k : ℕ} {f : V → ℕ}

theorem leaf_only {a : V} {x : Option V} (e : (addLeaf G a).Adj none x) : x = some a := by
  rw [addLeaf,SimpleGraph.fromEdgeSet_adj] at e
  rcases e.1 with ⟨t,_,r⟩|r
  · induction t using Sym2.ind with
    | _ u w => simp at r
  · change s(none,x) = s(none,some a) at r
    simpa [Sym2.eq_iff] using r

theorem leaf_restrict {a x y : V} (e : (addLeaf G a).Adj (some x) (some y)) : G.Adj x y := by
  rw [addLeaf,SimpleGraph.fromEdgeSet_adj] at e
  rcases e.1 with ⟨t,p,r⟩|r
  · induction t using Sym2.ind with
    | _ u w =>
      have h : G.Adj u w := p
      simp only [Sym2.map_mk,Sym2.eq_iff,Option.some.injEq] at r
      rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact h
      · exact h.symm
  · change s(some x,some y) = s(none,some a) at r
    simp at r

theorem leaf_forces_zero {a : V} {g : Option V → ℕ}
    (h : IsGraceful (addLeaf G a) (m+1) g) (z : g none = m+1) : g (some a) = 0 := by
  obtain ⟨x,y,e,p,q⟩ := h.extremes (by omega)
  have r := h.inj (q.trans z.symm)
  subst y
  rw [← leaf_only e.symm,p]

end GracefulTreeLabelingAndDecompositions
