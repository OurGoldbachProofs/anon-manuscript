import GracefulTreeLabelingAndDecompositions.GtlCliqueLabels

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} {m : ℕ} {f : V → ℕ}

theorem ruler_forced_two (h : IsGraceful (⊤ : SimpleGraph V) m f) (b : 10 ≤ m)
    (z : Mark f 0) (o : Mark f 1) (t : Mark f m) :
    ¬Mark f 2 ∧ ¬ Mark f (m-1) ∧ Mark f (m-2) := by
  have e : ¬Mark f 2 := fun a => by
    have := ruler h z o o a (by omega) (by omega)
    omega
  have r : ¬Mark f (m-1) := fun a => by
    have := ruler h z o a t (by omega) (by omega)
    omega
  refine ⟨e,r,?_⟩
  obtain ⟨u,v,p,q,d,l⟩ := near_end h (d := 2) (by omega)
  by_cases i : u = 2
  · exact (e (i ▸ p)).elim
  by_cases j : u = 1
  · have eq : v = m-1 := by omega
    exact (r (eq ▸ q)).elim
  have eq : v = m-2 := by omega
  exact eq ▸ q

theorem ruler_forced_four (h : IsGraceful (⊤ : SimpleGraph V) m f) (b : 10 ≤ m)
    (z : Mark f 0) (o : Mark f 1) (t : Mark f m) :
    ¬Mark f 3 ∧ ¬Mark f (m-4) ∧ Mark f 4 := by
  obtain ⟨e,_,a⟩ := ruler_forced_two h b z o t
  have r : ¬Mark f 3 := fun p => by
    have := ruler h o p a t (by omega) (by omega)
    omega
  have s : ¬Mark f (m-4) := fun p => by
    have := ruler h p a a t (by omega) (by omega)
    omega
  refine ⟨r,s,?_⟩
  obtain ⟨u,v,p,q,d,l⟩ := near_end h (d := 4) (by omega)
  have u₂ : u ≠ 2 := fun i => e (i ▸ p)
  have u₃ : u ≠ 3 := fun i => r (i ▸ p)
  have v₄ : v ≠ m-4 := fun i => s (i ▸ q)
  have v₃ : v ≠ m-3 := fun i => by
    have := ruler h z q o a (by omega) (by omega)
    omega
  have eq : u = 4 := by omega
  exact eq ▸ p

end GracefulTreeLabelingAndDecompositions
