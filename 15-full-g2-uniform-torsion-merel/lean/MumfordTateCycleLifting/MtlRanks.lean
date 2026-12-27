module

public import MumfordTateCycleLifting.MtlGluing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace MumfordTateCycleLifting

variable {S K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem rank_suffices (a : Realizations S K V) (h : BoundedSupportRank a) :
    Submodule.span K a.cycles.generic = a.tate := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨E, he, hu⟩ := bounded_generators a.cycles d
  obtain ⟨s, hs, hl⟩ := hd E he
  exact Submodule.eq_of_le_of_finrank_le (a.cycleHodge.trans a.absoluteHodge)
    (hl.trans (Submodule.finrank_mono (Submodule.span_mono (hu s hs))))

/-- Take a finite generating family once, before removing bad primes. -/
theorem eventual_stabilization (a : CycleAtlas S K V)
    (mono : ∀ s, Monotone (a.localGen s))
    (spread : ∀ x ∈ a.generic, ∃ d, ∃ E : Set S, E.Finite ∧ ∀ s ∉ E, x ∈ a.localGen s d) :
    ∃ D, ∀ d ≥ D, ∃ E : Set S, E.Finite ∧ ∀ s ∉ E,
      Submodule.span K (a.localGen s d) = Submodule.span K a.generic := by
  obtain ⟨n, f, hf⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (Submodule.span K a.generic))
  have hall : ∀ i : Fin n, f i ∈ Submodule.span K a.generic := by
    rw [← hf]
    exact fun i => Submodule.subset_span ⟨i, rfl⟩
  choose b bad fin he using fun i => spread_span a mono spread (hall i)
  obtain ⟨D, hu⟩ := (Set.finite_range b).exists_le
  refine ⟨D, fun d hd => ?_⟩
  obtain ⟨F, hF, hsub⟩ := bounded_generators a d
  refine ⟨F ∪ ⋃ i, bad i, hF.union (Set.finite_iUnion fin), fun s hs => ?_⟩
  refine le_antisymm (Submodule.span_mono (hsub s (fun h => hs (.inl h)))) ?_
  rw [← hf]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact Submodule.span_mono (mono s ((hu (b i) ⟨i,rfl⟩).trans hd))
    (he i s fun hi => hs (.inr (Set.mem_iUnion.mpr ⟨i, hi⟩)))

theorem rank_iff [Infinite S] (a : Realizations S K V)
    (mono : ∀ s, Monotone (a.cycles.localGen s))
    (spread : ∀ x ∈ a.cycles.generic, ∃ d, ∃ E : Set S, E.Finite ∧
      ∀ s ∉ E, x ∈ a.cycles.localGen s d) :
    BoundedSupportRank a ↔ Submodule.span K a.cycles.generic = a.tate := by
  refine ⟨rank_suffices a, fun h => ?_⟩
  obtain ⟨D, hd⟩ := eventual_stabilization a.cycles mono spread
  obtain ⟨E, he, hu⟩ := hd D le_rfl
  refine ⟨D, fun F hf => ?_⟩
  obtain ⟨s, hs⟩ := (he.union hf).exists_notMem
  refine ⟨s, fun h' => hs (.inr h'), ?_⟩
  dsimp only
  rw [hu s (fun h' => hs (.inl h')), h]

/-- A single good fibre outside the vertical locus suffices.
This version allows the bound to be chosen after the place. -/
theorem one_place (a : Realizations S K V) (d : ℕ) (s : S)
    (avoid : ∀ c, s ∉ a.cycles.vertical d c)
    (h : Module.finrank K a.tate ≤ Module.finrank K (Submodule.span K (a.cycles.localGen s d))) :
    Submodule.span K a.cycles.generic = a.tate := by
  have ht : a.cycles.localGen s d ⊆ a.cycles.generic := by
    intro x hx
    obtain ⟨c, hc⟩ := a.cycles.cover s d x hx
    exact a.cycles.transport d c s x hc (avoid c)
  exact Submodule.eq_of_le_of_finrank_le (a.cycleHodge.trans a.absoluteHodge)
    (h.trans (Submodule.finrank_mono (Submodule.span_mono ht)))

end MumfordTateCycleLifting
