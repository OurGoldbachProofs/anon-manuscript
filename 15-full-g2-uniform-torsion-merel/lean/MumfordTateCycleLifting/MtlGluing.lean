module

public import MumfordTateCycleLifting.MtlInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace MumfordTateCycleLifting

variable {S K V : Type} [Field K] [AddCommGroup V] [Module K V]

/-- Remove all vertical components for a fixed bound at once. -/
theorem bounded_generators (a : CycleAtlas S K V) (d : ℕ) :
    ∃ E : Set S, E.Finite ∧ ∀ s ∉ E, a.localGen s d ⊆ a.generic := by
  let := a.finiteChart d
  refine ⟨⋃ c, a.vertical d c, Set.finite_iUnion (a.finiteVertical d), ?_⟩
  intro s hs v hv
  obtain ⟨c, hc⟩ := a.cover s d v hv
  exact a.transport d c s v hc fun h => hs (Set.mem_iUnion.mpr ⟨c, h⟩)

/-- An exact presentation by two effective cycles with a common divisor
lifts over the same scalar field. Membership in generic means a single
effective cycle. The bound is on both parts after clearing denominators. -/
theorem signed_lift (a : CycleAtlas S K V) (x : V) (d : ℕ) (m : K) (hm : m ≠ 0)
    (h : OftenAtPlaces (fun s => ∃ u ∈ a.localGen s d, ∃ v ∈ a.localGen s d,
      m • x = u - v)) :
    ∃ u ∈ a.generic, ∃ v ∈ a.generic, x = m⁻¹ • (u - v) := by
  obtain ⟨E, he, hu⟩ := bounded_generators a d
  obtain ⟨s, hs, u, h1, v, h2, hx⟩ := h E he
  exact ⟨u, hu s hs h1, v, hu s hs h2, by rw [← hx, inv_smul_smul₀ hm]⟩

theorem support_span (a : CycleAtlas S K V) (d : ℕ) (x : V)
    (h : OftenAtPlaces (fun s => x ∈ Submodule.span K (a.localGen s d))) :
    x ∈ Submodule.span K a.generic := by
  obtain ⟨E, he, hu⟩ := bounded_generators a d
  obtain ⟨s, hs, hx⟩ := h E he
  exact Submodule.span_mono (hu s hs) hx

/-- Finite sums of generic generators spread to one uniform bound. -/
theorem spread_span (a : CycleAtlas S K V)
    (mono : ∀ s, Monotone (a.localGen s))
    (spread : ∀ x ∈ a.generic, ∃ d, ∃ E : Set S, E.Finite ∧ ∀ s ∉ E, x ∈ a.localGen s d)
    {x : V} (hx : x ∈ Submodule.span K a.generic) :
    ∃ d, ∃ E : Set S, E.Finite ∧ ∀ s ∉ E, x ∈ Submodule.span K (a.localGen s d) := by
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨d, E, he, h⟩ := spread v hv
    exact ⟨d, E, he, fun s hs => Submodule.subset_span (h s hs)⟩
  | zero => exact ⟨0, ∅, Set.finite_empty, fun _ _ => Submodule.zero_mem _⟩
  | add v w _ _ hv hw =>
    obtain ⟨d, E, he, hf⟩ := hv
    obtain ⟨e, F, hg, hi⟩ := hw
    refine ⟨max d e, E ∪ F, he.union hg, fun s hs => Submodule.add_mem _ ?_ ?_⟩
    · exact Submodule.span_mono (mono s (le_max_left d e)) (hf s (fun h => hs (.inl h)))
    · exact Submodule.span_mono (mono s (le_max_right d e)) (hi s (fun h => hs (.inr h)))
  | smul t v _ hv =>
    obtain ⟨d, E, he, hf⟩ := hv
    exact ⟨d, E, he, fun s hs => Submodule.smul_mem _ t (hf s hs)⟩

section
variable [TopologicalSpace V]

/-- Even a family of approximate classes suffices in a closed span. -/
theorem approximate_lift (a : CycleAtlas S K V)
    (hc : IsClosed (Submodule.span K a.generic : Set V))
    {x : V} (h : BoundedSupport a x) : x ∈ Submodule.span K a.generic := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨E, he, hu⟩ := bounded_generators a d
  by_contra hn
  obtain ⟨s, hs, y, hy, hm⟩ := hd _ hc.isOpen_compl hn E he
  exact hy (Submodule.span_mono (hu s hs) hm)

theorem support_iff [Infinite S] (a : CycleAtlas S K V)
    (hc : IsClosed (Submodule.span K a.generic : Set V))
    (mono : ∀ s, Monotone (a.localGen s))
    (spread : ∀ x ∈ a.generic, ∃ d, ∃ E : Set S, E.Finite ∧ ∀ s ∉ E, x ∈ a.localGen s d)
    (x : V) : BoundedSupport a x ↔ x ∈ Submodule.span K a.generic := by
  refine ⟨approximate_lift a hc, ?_⟩
  intro hx
  obtain ⟨d, E, he, hu⟩ := spread_span a mono spread hx
  refine ⟨d, fun U _ hxU F hf => ?_⟩
  obtain ⟨s, hs⟩ := (he.union hf).exists_notMem
  exact ⟨s, fun h => hs (.inr h), x, hxU, hu s (fun h => hs (.inl h))⟩

/-- The contrapositive is uniform on one open neighbourhood per bound. -/
theorem escaping_support (a : CycleAtlas S K V)
    (hc : IsClosed (Submodule.span K a.generic : Set V))
    {x : V} (hn : x ∉ Submodule.span K a.generic) :
    ∃ U : Set V, IsOpen U ∧ x ∈ U ∧ ∀ d, ∃ E : Set S, E.Finite ∧
      ∀ s ∉ E, ∀ y ∈ U, y ∉ Submodule.span K (a.localGen s d) := by
  refine ⟨_, hc.isOpen_compl, hn, fun d => ?_⟩
  obtain ⟨E, he, hu⟩ := bounded_generators a d
  exact ⟨E, he, fun s hs y hy h => hy (Submodule.span_mono (hu s hs) h)⟩

theorem full_span (a : Realizations S K V)
    (hc : IsClosed (Submodule.span K a.cycles.generic : Set V))
    (h : UniformCycleDegreeBound a) :
    a.tate = Submodule.span K a.cycles.generic ∧ a.hodge = a.tate := by
  have ht : a.tate ≤ Submodule.span K a.cycles.generic :=
    fun x hx => approximate_lift _ hc (h x hx)
  exact ⟨le_antisymm ht (a.cycleHodge.trans a.absoluteHodge),
    le_antisymm a.absoluteHodge (ht.trans a.cycleHodge)⟩

end

theorem tate_of_hodge_and_comparison (a : Realizations S K V)
    (hc : a.hodge ≤ Submodule.span K a.cycles.generic) (h : a.tate ≤ a.hodge) :
    a.tate = Submodule.span K a.cycles.generic :=
  le_antisymm (h.trans hc) (a.cycleHodge.trans a.absoluteHodge)

theorem complete_field_lift {L U : Type} [NontriviallyNormedField L] [CompleteSpace L]
    [AddCommGroup U] [TopologicalSpace U] [IsTopologicalAddGroup U] [T2Space U]
    [Module L U] [ContinuousSMul L U] [FiniteDimensional L U]
    (a : CycleAtlas S L U) {x : U} (h : BoundedSupport a x) :
    x ∈ Submodule.span L a.generic :=
  approximate_lift a (Submodule.isClosed_of_finiteDimensional _) h

end MumfordTateCycleLifting
