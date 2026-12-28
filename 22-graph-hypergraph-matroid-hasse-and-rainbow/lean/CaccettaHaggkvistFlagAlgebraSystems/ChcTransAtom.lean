import CaccettaHaggkvistFlagAlgebraSystems.ChcTransAutomorphism
import Mathlib.Data.Fintype.Powerset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-! Minimum rooted cuts, following the finite part of Hamidoune,
Extensions of the Moser-Scherck-Kemperman-Wehn Theorem, §§4–5.
We transport a single minimizing set and do not need uniqueness. -/

namespace Moser

variable {V : Type} [Fintype V] {A : V → V → Prop}

/-- Minimize the boundary first, then the size of the set. -/
theorem smallest_rooted (hL : Loopless A) (x : V) :
    ∃ K : Finset V, Rooted A x K ∧
      ∀ S, Rooted A x S → (boundary A K).card ≤ (boundary A S).card ∧
        ((boundary A S).card ≤ (boundary A K).card → K.card ≤ S.card) := by
  classical
  let F := Finset.univ.filter (Rooted A x)
  have hF (S : Finset V) : S ∈ F ↔ Rooted A x S := by simp [F]
  obtain ⟨B, hB, hb⟩ := Finset.exists_min_image F (fun S => (boundary A S).card)
    ⟨{x}, (hF _).mpr (rooted_singleton hL x)⟩
  let G := F.filter fun S => (boundary A S).card ≤ (boundary A B).card
  obtain ⟨K, hK, hk⟩ := Finset.exists_min_image G Finset.card
    ⟨B, Finset.mem_filter.mpr ⟨hB, le_rfl⟩⟩
  obtain ⟨hKF, hKB⟩ := Finset.mem_filter.mp hK
  refine ⟨K, (hF K).mp hKF, fun S hS => ?_⟩
  have hm := (hF S).mpr hS
  exact ⟨hKB.trans (hb S hm), fun h => hk S (Finset.mem_filter.mpr ⟨hm, h.trans hKB⟩)⟩

/-- All root vertices have minimizers with the same two cardinalities. -/
theorem uniform_minimizers (hL : Loopless A) (hT : VertexTransitive A) (v : V) :
    ∃ (m b : ℕ) (K : V → Finset V),
      (∀ x, Rooted A x (K x) ∧ (K x).card = m ∧ (boundary A (K x)).card = b) ∧
      ∀ x S, Rooted A x S → b ≤ (boundary A S).card ∧
        ((boundary A S).card ≤ b → m ≤ S.card) := by
  obtain ⟨B, hB, hb⟩ := smallest_rooted hL v
  choose K hK hm hd using transport hT hB
  refine ⟨B.card, (boundary A B).card, K, fun x => ⟨hK x, hm x, hd x⟩, ?_⟩
  intro x S hS
  obtain ⟨T, hT', ht, hc⟩ := transport hT hS v
  rw [← ht, ← hc]
  exact hb T hT'

/-- An arc into x from a vertex whose minimizing set contains x
forces that vertex to be in the outer boundary of the minimizing set of x. -/
theorem incoming_hits_boundary {m b : ℕ} {K : V → Finset V}
    (hk : ∀ x, Rooted A x (K x) ∧ (K x).card = m ∧ (boundary A (K x)).card = b)
    (hmin : ∀ x S, Rooted A x S → b ≤ (boundary A S).card ∧
      ((boundary A S).card ≤ b → m ≤ S.card))
    {x y : V} (he : A y x) (hx : x ∈ K y) : y ∈ boundary A (K x) := by
  classical
  have hy : y ∉ K x := fun h => (hk x).1.2 y h he
  refine mem_boundary.mpr ⟨hy, ?_⟩
  by_contra hn
  have hi : Rooted A x (K x ∩ K y) :=
    ⟨Finset.mem_inter.mpr ⟨(hk x).1.1, hx⟩,
      fun z hz => (hk x).1.2 z (Finset.mem_inter.mp hz).1⟩
  have hu : Rooted A y (K x ∪ K y) := by
    refine ⟨Finset.mem_union_right _ (hk y).1.1, ?_⟩
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact fun a => hn ⟨z, h, a⟩
    · exact (hk y).1.2 z h
  have hu' := (hmin y _ hu).1
  have hs := boundary_submodular A (K x) (K y)
  rw [(hk x).2.2, (hk y).2.2] at hs
  have hl := (hmin x _ hi).2 (by omega)
  have heq : K x ∩ K y = K y := Finset.eq_of_subset_of_card_le
    Finset.inter_subset_right (by rw [(hk y).2.1]; exact hl)
  have hmem := (hk y).1.1
  rw [← heq] at hmem
  exact hy (Finset.mem_inter.mp hmem).1

end Moser

end Chc
