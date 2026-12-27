import ListEdgeColoringPfaffianAndBurnsideSystems.LecGalHeavy
import ListEdgeColoringPfaffianAndBurnsideSystems.LecGalStable

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Galvin

variable {E A B : Type} {L : E → A} {R : E → B} {s : Finset E}

def Hits (L : E → A) (m : Finset E) (e : E) : Prop := ∃ x ∈ m, L e = L x

/-- A matching that can become the least colour: whenever it touches the
left endpoint of an edge whose right star is at least as large, it also
touches the right endpoint. -/
def Peel (L : E → A) (R : E → B) (s m : Finset E) : Prop :=
  m ⊆ s ∧ Independent (Line L R) m ∧
    ∀ e ∈ s, Hits L m e → (star L s (L e)).card ≤ (star R s (R e)).card → Hits R m e

theorem peel_single [DecidableEq B] {x : E} (hx : x ∈ s)
    (hn : ¬ (heavy L R s (L x)).Nonempty) : Peel L R s {x} := by
  refine ⟨Finset.singleton_subset_iff.mpr hx, ?_, ?_⟩
  · intro i hi j hj h
    exact h.1 ((Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm)
  rintro e he ⟨y, hy, hl⟩ le
  obtain rfl := Finset.mem_singleton.mp hy
  rw [hl] at le
  exact (hn ⟨R e, mem_heavy.mpr ⟨⟨e, he, hl, rfl⟩, le⟩⟩).elim

variable [DecidableEq E]

theorem peel_from_hall [DecidableEq B] {t : Finset A} (ht : t.Nonempty)
    {f : ↥t → B} (fi : Function.Injective f) (fm : ∀ a, f a ∈ heavy L R s a.val)
    (fs : ∀ b ∈ t.biUnion (heavy L R s), ∃ a, f a = b) :
    ∃ m, m.Nonempty ∧ Peel L R s m := by
  choose g gs gl gr using (fun a => (mem_heavy.mp (fm a)).1)
  let m := t.attach.image g
  have hne : m.Nonempty := by
    obtain ⟨a, ha⟩ := ht
    exact ⟨g ⟨a, ha⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _)⟩
  refine ⟨m, hne, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    exact gs a
  · intro x hx y hy h
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
    apply h.1
    apply congrArg g
    rcases h.2 with hl | hr
    · exact Subtype.ext ((gl a).symm.trans (hl.trans (gl b)))
    exact fi ((gr a).symm.trans (hr.trans (gr b)))
  rintro e he ⟨x, hx, hl⟩ le
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
  have hlt : L e ∈ t := by rw [hl, gl]; exact a.property
  have hr : R e ∈ heavy L R s (L e) := mem_heavy.mpr ⟨⟨e, he, rfl, rfl⟩, le⟩
  obtain ⟨b, hb⟩ := fs _ (Finset.mem_biUnion.mpr ⟨L e, hlt, hr⟩)
  exact ⟨g b, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), (hb.symm.trans (gr b).symm)⟩

theorem exists_peel (L : E → A) (R : E → B) (hs : s.Nonempty) :
    ∃ m, m.Nonempty ∧ Peel L R s m := by
  classical
  by_cases h : ∀ a ∈ s.image L, (heavy L R s a).Nonempty
  · obtain ⟨t, _, ht, f, fi, fm, fs⟩ := tight_hall h (heavy_deficit L R hs)
    exact peel_from_hall ht fi fm fs
  push Not at h
  obtain ⟨a, ha, hn⟩ := h
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  exact ⟨{x}, Finset.singleton_nonempty x, peel_single hx (Finset.not_nonempty_iff_eq_empty.mpr hn)⟩

end Lec.Galvin
