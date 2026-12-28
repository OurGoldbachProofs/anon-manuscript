import CaccettaHaggkvistFlagAlgebraSystems.ChcIndPair

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

namespace CSS

variable {V : Type} (A : V → V → Prop) (s : Finset V)

/-- Paths from x through y whose endpoint is not an out-neighbour of x. -/
noncomputable def paths [DecidableEq V] (x y : V) : ℕ := by
  classical
  exact if A x y then (localOut A (s \ localOut A s x) y).card else 0

theorem paths_sum [DecidableEq V] (v : V) :
    ∑ x ∈ s, paths A s v x = mass A (localOut A s v) (s \ localOut A s v) := by
  classical
  unfold mass
  conv_rhs => lhs; unfold localOut
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases e : A v x <;> simp [paths, e]

variable {A s}

theorem paths_middle [DecidableEq V] (ho : Oriented A) (ht : ¬ Triangle A)
    (s : Finset V) (v : V) :
    ∑ x ∈ s, paths A s x v ≤ mass (gap A) (s \ localOut A s v) (localOut A s v) := by
  classical
  have he : ∑ x ∈ s \ localOut A s v, paths A s x v = ∑ x ∈ s, paths A s x v := by
    refine Finset.sum_subset Finset.sdiff_subset fun x hx hn => ?_
    have ev : A v x := (mem_localOut.mp (by
      by_contra h
      exact hn (Finset.mem_sdiff.mpr ⟨hx,h⟩))).2
    simp [paths, ho ev]
  rw [← he]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases e : A x v
  · simp only [paths, e, ↓reduceIte]
    refine Finset.card_le_card fun y hy => ?_
    obtain ⟨hy', ev⟩ := mem_localOut.mp hy
    obtain ⟨hys,hn⟩ := Finset.mem_sdiff.mp hy'
    exact mem_localOut.mpr ⟨mem_localOut.mpr ⟨hys,ev⟩, fun heq => ho e (heq ▸ ev),
      fun ex => hn (mem_localOut.mpr ⟨hys,ex⟩), fun ey => ht ⟨x,v,y,e,ev,ey⟩⟩
  · simp [paths, e]

/-- A cut with enough missing pairs to pay for all arcs crossing forward. -/
theorem pivot [DecidableEq V] (ho : Oriented A) (ht : ¬ Triangle A)
    (hs : s.Nonempty) : ∃ v ∈ s,
    mass A (localOut A s v) (s \ localOut A s v) ≤
      mass (gap A) (s \ localOut A s v) (localOut A s v) := by
  have h : ∃ v ∈ s, (∑ x ∈ s, paths A s v x) ≤ ∑ x ∈ s, paths A s x v := by
    by_contra hn
    have hh := Finset.sum_lt_sum_of_nonempty hs (fun v hv =>
      lt_of_not_ge fun he => hn ⟨v,hv,he⟩ :
      ∀ v ∈ s, (∑ x ∈ s, paths A s x v) < ∑ x ∈ s, paths A s v x)
    exact (ne_of_lt hh) Finset.sum_comm
  obtain ⟨v,hv,hc⟩ := h
  rw [paths_sum] at hc
  exact ⟨v,hv,hc.trans (paths_middle ho ht s v)⟩

end CSS

end Chc
