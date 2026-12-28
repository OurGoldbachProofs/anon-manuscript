import CaccettaHaggkvistFlagAlgebraSystems.ChcTransBoundary

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

variable {V : Type} (A : V → V → Prop)

/-- Ordered arcs are preserved in both directions by a permutation taking
any specified vertex to any other vertex. -/
def VertexTransitive : Prop :=
  ∀ x y : V, ∃ e : V ≃ V, e x = y ∧ ∀ u v, A (e u) (e v) ↔ A u v

namespace Moser

/-- A set rooted at a vertex and containing none of its predecessors. -/
def Rooted (x : V) (S : Finset V) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, ¬ A y x

variable {A} {e : V ≃ V} {S : Finset V} {x : V}

theorem rooted_singleton (hL : Loopless A) (x : V) : Rooted A x {x} := by
  refine ⟨Finset.mem_singleton_self _, ?_⟩
  intro y hy
  rw [Finset.mem_singleton.mp hy]
  exact hL x

theorem Rooted.map (h : Rooted A x S) (he : ∀ u v, A (e u) (e v) ↔ A u v) :
    Rooted A (e x) (S.map e.toEmbedding) := by
  refine ⟨Finset.mem_map.mpr ⟨x, h.1, rfl⟩, ?_⟩
  intro y hy
  obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
  exact fun a => h.2 z hz ((he z x).mp a)

theorem map_mem (e : V ≃ V) {u : V} {U : Finset V} :
    e u ∈ U.map e.toEmbedding ↔ u ∈ U := Finset.mem_map' e.toEmbedding

variable [Fintype V]

theorem card_boundary_map (he : ∀ u v, A (e u) (e v) ↔ A u v) (S : Finset V) :
    (boundary A (S.map e.toEmbedding)).card = (boundary A S).card := by
  have h : boundary A (S.map e.toEmbedding) = (boundary A S).map e.toEmbedding := by
    ext y
    obtain ⟨w, rfl⟩ := e.surjective y
    rw [mem_boundary, map_mem e, map_mem e,
      mem_boundary]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨z, hz, hz'⟩
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hz
      exact ⟨v, hv, (he v w).mp hz'⟩
    · rintro ⟨z, hz, hz'⟩
      exact ⟨e z, Finset.mem_map.mpr ⟨z, hz, rfl⟩, (he z w).mpr hz'⟩
  rw [h, Finset.card_map]

theorem transport (hT : VertexTransitive A) (h : Rooted A x S) (y : V) :
    ∃ U : Finset V, Rooted A y U ∧ U.card = S.card ∧
      (boundary A U).card = (boundary A S).card := by
  obtain ⟨e, rfl, he⟩ := hT x y
  exact ⟨_, h.map he, Finset.card_map _, card_boundary_map he S⟩

end Moser

variable {A}

theorem VertexTransitive.regular [Fintype V] (h : VertexTransitive A) (x : V) :
    Regular A (out A x).card := by
  intro y
  obtain ⟨e, rfl, he⟩ := h x y
  have him : out A (e x) = (out A x).map e.toEmbedding := by
    ext v
    obtain ⟨u, rfl⟩ := e.surjective v
    rw [mem_out, he, Moser.map_mem e, mem_out]
  rw [him, Finset.card_map]

theorem VertexTransitive.reverse (h : VertexTransitive A) :
    VertexTransitive (fun u v => A v u) := by
  intro x y
  obtain ⟨e, hxy, he⟩ := h x y
  exact ⟨e, hxy, fun u v => he v u⟩

end Chc
