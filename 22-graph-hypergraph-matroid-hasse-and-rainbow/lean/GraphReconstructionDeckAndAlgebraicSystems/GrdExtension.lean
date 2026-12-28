import GraphReconstructionDeckAndAlgebraicSystems.GrdDegreeDeck

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type}

theorem link_le_one (A : SimpleGraph V) (a b : V) : link A a b ≤ 1 := by
  classical
  unfold link
  split <;> decide

variable [Fintype V] {G H : SimpleGraph V}

theorem fullFromInclusion (p : Equiv.Perm V) (hm : dartMass G = dartMass H)
    (hp : ∀ x y, G.Adj x y → H.Adj (p x) (p y)) : Nonempty (G ≃g H) := by
  classical
  have le (x y : V) : link G x y ≤ link H (p x) (p y) := by
    by_cases h : G.Adj x y
    · simp [link, h, hp _ _ h]
    · simp [link, h]
  refine ⟨⟨p, ?_⟩⟩
  intro a b
  change H.Adj (p a) (p b) ↔ G.Adj a b
  refine ⟨fun t => ?_, hp a b⟩
  by_contra k
  have ht : link G a b < link H (p a) (p b) := by simp [link, t, k]
  have h : dartMass G < dartMass H := by
    unfold dartMass valence
    rw [← Equiv.sum_comp p (fun i => ∑ j, link H i j)]
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨a, Finset.mem_univ _, ?_⟩
    · rw [← Equiv.sum_comp p (link H (p i))]
      exact Finset.sum_le_sum fun _ _ => le _ _
    · rw [← Equiv.sum_comp p (link H (p a))]
      exact Finset.sum_lt_sum (fun _ _ => le _ _) ⟨b, Finset.mem_univ _, ht⟩
  exact h.ne hm

theorem residual_paired [DecidableEq V] (p : Equiv.Perm V) (v a : V) (ha : a ≠ v)
    (hp : ∀ x y, x ≠ v → y ≠ v → (G.Adj x y ↔ H.Adj (p x) (p y))) :
    residual G v a = residual H (p v) (p a) := by
  apply Fintype.sum_equiv p
  intro b
  simp only [Equiv.apply_eq_iff_eq]
  split
  · rfl
  · rename_i hb
    exact link_congr (hp a b ha hb)

end GraphReconstructionDeckAndAlgebraicSystems
