module

public import StructuralGraphsAndMatroidFlow.ColrMarriage

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace StructuralGraphsAndMatroidFlow
open Finset
open scoped Classical

/-- A triangle with k parallel copies on each side. The first index is the
unique vertex missed by an edge, the second distinguishes parallel edges. -/
def triangleIncidence (k : ℕ) (v : Fin 3) (e : Fin 3 × Fin k) : Prop := v ≠ e.1

theorem triangle_incidence_counts (k : ℕ) :
    (∀ e, (univ.filter (fun v => triangleIncidence k v e)).card = 2) ∧
    (∀ v, (univ.filter (triangleIncidence k v)).card = 2*k) := by
  constructor
  · intro e
    have he : univ.filter (fun v => triangleIncidence k v e) = univ.erase e.1 := by
      ext v
      rw [mem_filter, mem_erase]
      simp [triangleIncidence]
    rw [he, card_erase_of_mem (mem_univ _)]
    simp
  intro v
  have hv : univ.filter (triangleIncidence k v) =
      (univ.erase v) ×ˢ (univ : Finset (Fin k)) := by
    ext e
    simp [triangleIncidence, ne_comm]
  rw [hv, card_product, card_erase_of_mem (mem_univ _)]
  simp

theorem triangle_edge_colors_iff (k d : ℕ) :
    (∃ c : Fin 3 × Fin k → Fin d, ∀ v : Fin 3, ∀ e f,
      triangleIncidence k v e → triangleIncidence k v f → c e = c f → e = f) ↔ 3*k ≤ d := by
  constructor
  · rintro ⟨c, hc⟩
    have hp : ∀ i j : Fin 3, ∃ m : Fin 3, m ≠ i ∧ m ≠ j := by decide
    have hi : Function.Injective c := by
      intro e f he
      obtain ⟨m, hm, hm'⟩ := hp e.1 f.1
      exact hc m e f hm hm' he
    simpa using Fintype.card_le_of_injective c hi
  intro h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 3 × Fin k) ≤ Fintype.card (Fin d) by simpa using h)
  exact ⟨f, fun _ _ _ _ _ h => f.injective h⟩

/-- Simplicity in Vizing's bound cannot be replaced by looplessness. -/
theorem doubled_triangle_wall :
    (∀ e, (univ.filter (fun v => triangleIncidence 2 v e)).card = 2) ∧
    (∀ v, (univ.filter (triangleIncidence 2 v)).card = 4) ∧
    ¬∃ c : Fin 3 × Fin 2 → Fin 5, ∀ v : Fin 3, ∀ e f,
      triangleIncidence 2 v e → triangleIncidence 2 v f → c e = c f → e = f :=
  ⟨(triangle_incidence_counts 2).1, (triangle_incidence_counts 2).2,
    fun hc => (by decide : ¬3*2 ≤ 5) ((triangle_edge_colors_iff 2 5).mp hc)⟩

/-- With only two vertices, arbitrarily many parallel edges are list-colorable
at their exact degree. -/
theorem parallel_pair_wall (k d : ℕ) :
    (∀ L : Fin k → Finset ℕ, (∀ e, d ≤ (L e).card) →
      ∃ c : Fin k → ℕ, (∀ e, c e ∈ L e) ∧ Function.Injective c) ↔ k ≤ d := by
  constructor
  · intro h
    obtain ⟨c, hc, hi⟩ := h (fun _ => range d) (by simp)
    have he := card_le_card_of_injOn c
      (show Set.MapsTo c (univ : Finset (Fin k)) (range d) from fun e _ => hc e) hi.injOn
    simpa using he
  intro h L hL
  let l : Fin k → Unit := fun _ => ()
  have aux : ∀ {A : Type} (g : Fin k → A), FiberBound g univ d := by
    intro A g x
    exact (card_filter_le _ _).trans (by simpa using h)
  have hl := aux l
  obtain ⟨c, hc, hi, _⟩ := galvin l l d hl hl L hL
  exact ⟨c, hc, fun e f => hi e f rfl⟩

end StructuralGraphsAndMatroidFlow
