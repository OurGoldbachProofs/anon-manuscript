import ListEdgeColoringPfaffianAndBurnsideSystems.LecSignLocal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Sign


variable {V E : Type} {d : ℕ} {I : Flags E V d}

abbrev Matching (I : Flags E V d) := {s : Finset E // Perfect I s}

def Covers (f : Fin d → Matching I) : Prop := ∀ e, ∃! a, e ∈ (f a).val

variable [Fintype E]

instance matchingFinite (I : Flags E V d) : Fintype (Matching I) :=
  Fintype.ofFinite _

instance coversDecidable : DecidablePred (Covers (I := I)) := fun _ => Classical.propDecidable _

abbrev Decomposition (I : Flags E V d) := {f : Fin d → Matching I // Covers f}

def decomposition (c : {c // Proper I c}) : Decomposition I :=
  ⟨fun a => ⟨fiber c.val a,perfect_fiber c.property a⟩, fun e =>
    ⟨c.val e,mem_fiber.mpr rfl,fun _ h => (mem_fiber.mp h).symm⟩⟩

@[simp] theorem decomposition_mem (c : {c // Proper I c}) (e : E) (a : Fin d) :
    e ∈ ((decomposition c).val a).val ↔ c.val e = a := mem_fiber

theorem decomposition_injective : Function.Injective (decomposition (I := I)) := by
  intro c c' h
  apply Subtype.ext
  funext e
  have he : e ∈ ((decomposition c).val (c'.val e)).val := by rw [h]; simp
  exact mem_fiber.mp he

theorem decomposition_surjective : Function.Surjective (decomposition (I := I)) := by
  intro f
  let c := fun e => Classical.choose (f.property e)
  have he (a : Fin d) : fiber c a = (f.val a).val := by
    ext e
    rw [mem_fiber]
    obtain ⟨hm,hu⟩ := Classical.choose_spec (f.property e)
    exact ⟨fun h => h ▸ (show e ∈ (f.val (c e)).val from hm), fun h => (hu _ h).symm⟩
  have hc : Proper I c := proper_of_perfect fun a => by rw [he]; exact (f.val a).property
  exact ⟨⟨c,hc⟩, Subtype.ext (funext fun a => Subtype.ext (he a))⟩

def colorsEquiv (I : Flags E V d) : {c // Proper I c} ≃ Decomposition I :=
  Equiv.ofBijective _ ⟨decomposition_injective, decomposition_surjective⟩

omit [Fintype E] in
theorem matching_nonempty [Nonempty V] (m : Matching I) : m.val.Nonempty := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨⟨e,_⟩,_⟩ := m.property.2 v
  exact ⟨e.val,e.property⟩

omit [Fintype E] in
theorem decomposition_inj [Nonempty V] (f : Decomposition I) : Function.Injective f.val := by
  intro a b h
  obtain ⟨e,he⟩ := matching_nonempty (f.val a)
  exact (f.property e).unique he (by rw [← h]; exact he)

end Lec.Sign

