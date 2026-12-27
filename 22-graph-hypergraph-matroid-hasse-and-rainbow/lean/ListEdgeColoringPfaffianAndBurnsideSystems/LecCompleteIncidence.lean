import ListEdgeColoringPfaffianAndBurnsideSystems.LecCompleteFlags

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Complete

variable {d : ℕ}

def Incident (v : Option (Fin d)) (e : Edge d) : Prop :=
  ∃ i, Sign.port (flags d) v i = e

theorem incident_some (i : Fin d) (e : Edge d) :
    Incident (some i) e ↔ e.val.1 = i ∨ e.val.2 = i := by
  constructor
  · rintro ⟨j, rfl⟩
    rcases le_total i j with h | h
    · exact .inl (min_eq_left h)
    exact .inr (max_eq_left h)
  rintro (rfl | rfl)
  · exact ⟨_, edge_self e⟩
  exact ⟨e.val.1, (edge_swap _ _).trans (edge_self e)⟩

theorem incident_none (e : Edge d) : Incident none e ↔ e.val.1 = e.val.2 := by
  constructor
  · rintro ⟨i, rfl⟩
    simp [edge]
  intro h
  exact ⟨e.val.1, by rw [port_none]; exact (congrArg (edge _) h).trans (edge_self e)⟩

theorem incident_at_infinity (i : Fin d) (e : Edge d) :
    Incident none e ∧ Incident (some i) e ↔ e = edge i i := by
  rw [incident_none, incident_some]
  constructor
  · intro h
    have ha : e.val.1 = i := h.2.elim id (h.1.trans ·)
    exact (edge_self e).symm.trans (by rw [← h.1, ha])
  rintro rfl
  simp [edge]

theorem incident_pair {i j : Fin d} (hne : i ≠ j) (e : Edge d) :
    Incident (some i) e ∧ Incident (some j) e ↔ e = edge i j := by
  constructor
  · rw [incident_some, incident_some]
    rintro ⟨h | h, k | k⟩
    · exact (hne (h.symm.trans k)).elim
    · exact (edge_self e).symm.trans (by rw [h, k])
    · exact (edge_self e).symm.trans (by rw [h, k, edge_swap])
    exact (hne (h.symm.trans k)).elim
  rintro rfl
  exact ⟨⟨j, rfl⟩, ⟨i, edge_swap j i⟩⟩

/-- Every two distinct vertices have exactly one common edge. -/
theorem complete (v w : Option (Fin d)) (hne : v ≠ w) :
    ∃! e, Incident v e ∧ Incident w e := by
  cases v <;> cases w
  · exact (hne rfl).elim
  · simp only [incident_at_infinity]
    exact existsUnique_eq
  · simp_rw [and_comm, incident_at_infinity]
    exact existsUnique_eq
  simp only [incident_pair (fun h => hne (congrArg some h))]
  exact existsUnique_eq

theorem two_ends (e : Edge d) :
    ∃ v w, v ≠ w ∧ ∀ z, Incident z e ↔ z = v ∨ z = w := by
  by_cases h : e.val.1 = e.val.2
  · refine ⟨none, some e.val.1, by simp, ?_⟩
    rintro (_ | i)
    · simp [incident_none, h]
    simp [incident_some, h, eq_comm]
  refine ⟨some e.val.1, some e.val.2, by simpa, ?_⟩
  rintro (_ | i)
  · simp [incident_none, h]
  simp [incident_some, eq_comm]

theorem adjacent_iff (e f : Edge d) :
    Sign.adjacent (flags d) e f ↔ e ≠ f ∧ ∃ v, Incident v e ∧ Incident v f := by
  constructor
  · rintro ⟨hn, v, i, j, he, hf⟩
    exact ⟨hn, v, ⟨i, he⟩, ⟨j, hf⟩⟩
  rintro ⟨hn, v, ⟨i, he⟩, ⟨j, hf⟩⟩
  exact ⟨hn, v, i, j, he, hf⟩

end Lec.Complete
