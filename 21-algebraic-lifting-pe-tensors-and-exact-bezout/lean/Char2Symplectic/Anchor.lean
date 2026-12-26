import Char2Symplectic.Rooted

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Hermitian
open scoped symmDiff

variable {ι : Type*} {R E F : Set ι → Prop} {a p : ι} {Y : Set ι}

/-- Members forced by the exterior of a support-minimal solution. -/
def Mandatory (R : Set ι → Prop) (Y : Set ι) : Prop :=
  Y = ∅ ∨ ∃ U : Set ι → Prop, ExchangeLaw U ∧ U Y ∧ (∃ i ∈ Y, U {i}) ∧
    (∀ Z, U Z → Z ⊆ Y) ∧ ∀ Z, U Z → R Z → Z = Y

theorem mandatory_of_minimum (hx : ExchangeLaw F) (hz : F ∅)
    (hr : R ∅) (ht : Rooted F p Y)
    (hm : ∀ Z, Z ⊂ Y → R Z → ¬ Rooted F p Z) :
    Mandatory R Y := by
  by_cases h : Y = ∅
  · exact Or.inl h
  right
  let U : Set ι → Prop := fun Z => Rooted F p Z ∧ Z ⊆ Y
  have hu : ExchangeLaw U := by
    intro X Z hX hZ i hi
    obtain ⟨j,hj,hr'⟩ := rooted_exchange hx hX.1 hZ.1 i hi
    refine ⟨j,hj,hr',?_⟩
    have h₁ := hX.2
    have h₂ := hZ.2
    intro t ht'
    simp only [Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff] at *
    grind
  refine ⟨U,hu,⟨ht,Set.Subset.rfl⟩,?_,fun _ hZ => hZ.2,?_⟩
  · rcases root_entry hx hz ht with h₀ | ⟨i,hi,hp⟩
    · exact False.elim (hm ∅ (Set.empty_ssubset.mpr (Set.nonempty_iff_ne_empty.mpr h))
        hr (by simp [Rooted,h₀]))
    exact ⟨i,hi,⟨by rintro rfl; exact ht.1 hi,hp⟩,Set.singleton_subset_iff.mpr hi⟩
  intro Z hZ hR
  by_contra hn
  exact hm Z (Set.ssubset_iff_subset_ne.mpr ⟨hZ.2,hn⟩) hR hZ.1

/-- Local proof search with a known singleton. -/
inductive Protected (R : Set ι → Prop) (a : ι) : Set ι → Prop
  | base {Y : Set ι} (h : R Y) : Protected R a Y
  | step {Y : Set ι} (i : ι) (hi : i ∈ ({a} : Set ι) ∆ Y) (X : Set ι)
      (hx : X = {a} ∨ X = Y)
      (partners : ∀ j ∈ ({a} : Set ι) ∆ Y, Protected R a (X ∆ {i,j})) :
      Protected R a Y

def Compatible (R : Set ι → Prop) (a : ι) (Y : Set ι) : Prop :=
  ∀ U : Set ι → Prop, ExchangeLaw U → U {a} → U Y → ∃ Z, R Z ∧ U Z

theorem protected_sound (h : Protected R a Y) : Compatible R a Y := by
  intro U law ha hy
  induction h with
  | base h => exact ⟨_,h,hy⟩
  | @step Y i hi X hx _ ih =>
    have move : ∃ j ∈ ({a} : Set ι) ∆ Y, U (X ∆ {i,j}) := by
      rcases hx with rfl | rfl
      · exact law ha hy i hi
      rw [symmDiff_comm] at hi ⊢
      exact law hy ha i hi
    obtain ⟨j,hj,h⟩ := move
    exact ih j hj h

/-- Forward inclusion on a minimal solution and reverse repair use
different tests. The reverse repair can leave the given support. -/
def Anchored (R E : Set ι → Prop) (a : ι) (even : Set ι → Prop) : Prop :=
  R ∅ ∧ E ∅ ∧ (∀ Z, R Z → even Z → Mandatory R Z → E Z) ∧
    ∀ Z, E Z → ¬R Z → Shield R Z ∨ Compatible R a Z

theorem transfer_anchor {even : Set ι → Prop} (h : Anchored R E a even)
    (hx : ExchangeLaw F) (hz : F ∅) (hy : R Y) (ht : Rooted F p Y)
    (hm : ∀ Z, Z ⊂ Y → R Z → ¬ Rooted F p Z) (he : even Y) : E Y :=
  h.2.2.1 Y hy he (mandatory_of_minimum hx hz h.1 ht hm)

theorem restore_anchor {even : Set ι → Prop} (h : Anchored R E a even)
    (hx : ExchangeLaw F) (hz : F ∅) (ha : Rooted F p {a})
    (hy : E Y) (ht : Rooted F p Y) : ∃ Z, R Z ∧ Rooted F p Z := by
  by_cases hr : R Y
  · exact ⟨Y,hr,ht⟩
  rcases h.2.2.2 Y hy hr with hs | hc
  · have hn : Y ≠ ∅ := fun e => hr (e.symm ▸ h.1)
    obtain ⟨Z,_,hR,hF⟩ := shortcut hs hx hz h.1 ht hn
    exact ⟨Z,hR,hF⟩
  exact hc _ (rooted_exchange hx) ha ht

/-- Cut all nodes using new tuples at once. Every live cut wire
points into a previously inactive node at an admissible port. -/
theorem activate {J : Type*} (active : Finset J) (owner : ι → J)
    (good : ι → Prop) (hx : ExchangeLaw F) (hz : F ∅)
    (ht : Rooted F p Y) (hno : ¬ F {p})
    (hc : ∀ j ∈ Y, good j ∧ owner j ∉ active) [DecidableEq J] :
    ∃ a ∈ Y, Rooted F p {a} ∧ good a ∧
      (insert (owner a) active).card = active.card + 1 := by
  obtain ⟨a,ha,hpa⟩ := (root_entry hx hz ht).resolve_left hno
  exact ⟨a,ha,⟨by rintro rfl; exact ht.1 ha,hpa⟩,(hc a ha).1,
    Finset.card_insert_of_notMem (hc a ha).2⟩

end Char2Symplectic.Hermitian
