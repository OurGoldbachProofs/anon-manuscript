import ErdosHajnalBlockadesAndSixVertexSystems.EhbAPathFour

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {V : Type} {G : SimpleGraph V}

/-- An anticomplete cut, with both sides inhabited. -/
def AntiCut (G : SimpleGraph V) (s : Set V) : Prop :=
  s.Nonempty ∧ sᶜ.Nonempty ∧ ∀ x ∈ s, ∀ y ∉ s, ¬ G.Adj x y

/-- One of the graph and its complement admits a nontrivial anticomplete cut. -/
def Split (G : SimpleGraph V) : Prop :=
  (∃ s, AntiCut G s) ∨ (∃ s, AntiCut Gᶜ s)

theorem split_compl : Split Gᶜ ↔ Split G := by
  rw [Split, compl_compl, or_comm, Split]

theorem antiCut_swap {s : Set V} (h : AntiCut G s) : AntiCut G sᶜ := by
  refine ⟨h.2.1, by rw [compl_compl]; exact h.1, ?_⟩
  intro x hx y hy hxy
  exact h.2.2 y (Classical.byContradiction hy) x hx hxy.symm

theorem nonsplit_edge (h : ¬ Split G) {s : Set V} (hs : s.Nonempty) (ht : sᶜ.Nonempty) :
    ∃ x ∈ s, ∃ y ∉ s, G.Adj x y := by
  by_contra! hn
  exact h (Or.inl ⟨s, hs, ht, hn⟩)

abbrev puncture (v : V) := {x : V | x ≠ v}

theorem puncture_compl (G : SimpleGraph V) (v : V) :
    (G.induce (puncture v))ᶜ = Gᶜ.induce (puncture v) := by
  ext x y
  simp [Subtype.ext_iff]

/-- If the whole graph admits no split, the deleted vertex must see each
part of every anticomplete cut of the remaining graph. -/
theorem sees_side (h : ¬ Split G) (v : V) {s : Set (puncture v)}
    (ha : AntiCut (G.induce (puncture v)) s) :
    ∃ x ∈ s, G.Adj x.val v := by
  let t := Subtype.val '' s
  have ht : v ∉ t := by
    rintro ⟨x, _, he⟩
    exact x.property he
  obtain ⟨x, ⟨u, hu, rfl⟩, y, hy, he⟩ :=
    nonsplit_edge h (ha.1.image Subtype.val) (show tᶜ.Nonempty from ⟨v, ht⟩)
  by_cases hv : y = v
  · exact ⟨u, hu, hv ▸ he⟩
  · have hys : (⟨y, hv⟩ : puncture v) ∉ s := fun hs => hy ⟨_, hs, rfl⟩
    exact (ha.2.2 _ hu _ hys he).elim

/-- A vertex in a graph admitting no split has both a neighbour and a
non-neighbour other than itself. -/
theorem nonsplit_mixed [Nontrivial V] (h : ¬ Split G) (v : V) :
    (∃ x, G.Adj x v) ∧ (∃ x, Gᶜ.Adj x v) := by
  obtain ⟨w, hw⟩ := exists_ne v
  have ht : ({v} : Set V)ᶜ.Nonempty := ⟨w, hw⟩
  obtain ⟨u, hu, x, _, hx⟩ := nonsplit_edge h (Set.singleton_nonempty v) ht
  obtain ⟨z, hz, y, _, hy⟩ := nonsplit_edge (mt split_compl.mp h)
    (Set.singleton_nonempty v) ht
  rw [Set.mem_singleton_iff] at hu hz
  subst u z
  exact ⟨⟨x, hx.symm⟩, ⟨y, hy.symm⟩⟩

/-- A non-neighbour and a neighbour of the deleted vertex are adjacent.
Such an edge defeats every putative anticomplete cut of the puncture. -/
theorem crossing_neighbourhood [Nontrivial V] (h : ¬ Split G) (v : V) :
    ∃ x y : puncture v, ¬ G.Adj x.val v ∧ G.Adj y.val v ∧ G.Adj x.val y.val := by
  obtain ⟨_, u, hu⟩ := nonsplit_mixed h v
  let t := {x | Gᶜ.Adj x v}
  obtain ⟨x, hx, y, hy, hxy⟩ := nonsplit_edge h
    (show t.Nonempty from ⟨u, hu⟩) (show tᶜ.Nonempty from ⟨v, Gᶜ.loopless.irrefl v⟩)
  have hnx := (G.compl_adj x v).mp hx
  have hny : y ≠ v := by rintro rfl; exact hnx.2 hxy
  have hyv : G.Adj y v := Classical.byContradiction (fun hn =>
    hy ((G.compl_adj y v).mpr ⟨hny, hn⟩))
  exact ⟨⟨x, hnx.1⟩, ⟨y, hny⟩, hnx.2, hyv, hxy⟩

end Ehb
