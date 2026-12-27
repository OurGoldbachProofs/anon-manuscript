module
public import BooleanFourierAndSunflowers.FamilyMilner
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BooleanFourierAndSunflowers.Family
open Finset
open scoped FinsetFamily

variable {α : Type*} [DecidableEq α]
variable {A : Finset (Finset α)} {s t U : Finset α} {p q : α} {k : ℕ} {r : α → ℕ}

/-- Shifted relative to an ordered set of allowed points. -/
def shifted (r : α → ℕ) (U : Finset α) (A : Finset (Finset α)) : Prop :=
  ∀ p ∈ U, ∀ q ∈ U, r p < r q → ∀ s ∈ A, p ∉ s → q ∈ s → insert p (s.erase q) ∈ A

def weight (r : α → ℕ) (A : Finset (Finset α)) := ∑ s ∈ A, ∑ i ∈ s, r i

def shift (p q : α) (A : Finset (Finset α)) := UV.compression {p} {q} A

theorem moveEq (hne : p ≠ q) (hp : p ∉ s) (hq : q ∈ s) :
    UV.compress {p} {q} s = insert p (s.erase q) := by
  rw [UV.compress_of_disjoint_of_le (by simpa using hp) (singleton_subset_iff.mpr hq)]
  change (s ∪ {p}) \ {q} = _
  rw [union_singleton, sdiff_singleton_eq_erase, erase_insert_of_ne hne]

theorem mem_shift (hne : p ≠ q) :
    s ∈ shift p q A ↔
      (s ∈ A ∧ (p ∉ s → q ∈ s → insert p (s.erase q) ∈ A)) ∨
      (∃ t ∈ A, p ∉ t ∧ q ∈ t ∧ insert p (t.erase q) = s) := by
  unfold shift
  rw [UV.mem_compression]
  constructor
  · rintro (⟨hs, hc⟩ | ⟨hs, t, ht, rfl⟩)
    · exact .inl ⟨hs, fun hp hq => moveEq hne hp hq ▸ hc⟩
    · have h : p ∉ t ∧ q ∈ t := by
        by_contra h
        have h' : ¬(Disjoint ({p} : Finset α) t ∧ ({q} : Finset α) ≤ t) := by
          simpa only [disjoint_singleton_left, singleton_subset_iff] using h
        exact hs (by simpa only [UV.compress, ite_eq_right h'] using ht)
      exact .inr ⟨t, ht, h.1, h.2, (moveEq hne h.1 h.2).symm⟩
  · rintro (⟨hs, h⟩ | ⟨t, ht, hp, hq, rfl⟩)
    · refine .inl ⟨hs, ?_⟩
      by_cases hm : p ∉ s ∧ q ∈ s
      · rw [moveEq hne hm.1 hm.2]; exact h hm.1 hm.2
      · simpa only [UV.compress, disjoint_singleton_left, singleton_subset_iff,
          ite_eq_right hm] using hs
    · rw [← moveEq hne hp hq]
      exact UV.mem_compression.mp (UV.compress_mem_compression ht)

theorem shiftCard (p q : α) (A : Finset (Finset α)) : #(shift p q A) = #A :=
  UV.card_compression _ _ _

theorem shiftSized (p q : α) (hu : (A : Set (Finset α)).Sized k) :
    (shift p q A : Set (Finset α)).Sized k :=
  hu.uvCompression (by simp)

theorem shiftIntersecting (hne : p ≠ q) (hi : (A : Set (Finset α)).Intersecting) :
    (shift p q A : Set (Finset α)).Intersecting := by
  have mix : ∀ s ∈ A, (p ∉ s → q ∈ s → insert p (s.erase q) ∈ A) →
      ∀ t ∈ A, p ∉ t → ¬Disjoint s (insert p (t.erase q)) := by
    intro s hs h t ht hpt hd
    have hp : p ∉ s := disjoint_right.mp hd (mem_insert_self _ _)
    obtain ⟨i, his, hit⟩ := not_disjoint_iff.mp (hi hs ht)
    have hiq : i = q := by
      by_contra hn
      exact disjoint_left.mp hd his (mem_insert_of_mem (mem_erase.mpr ⟨hn, hit⟩))
    subst i
    obtain ⟨j, hjs, hjt⟩ := not_disjoint_iff.mp (hi (h hp his) ht)
    rcases mem_insert.mp hjs with rfl | hjs
    · exact hpt hjt
    obtain ⟨hjq, hj⟩ := mem_erase.mp hjs
    exact disjoint_left.mp hd hj (mem_insert_of_mem (mem_erase.mpr ⟨hjq, hjt⟩))
  intro s hs0 t ht0
  rcases (mem_shift hne).mp hs0 with ⟨hs, h⟩ | ⟨s, hs, hp, _, rfl⟩ <;>
    rcases (mem_shift hne).mp ht0 with ⟨ht, g⟩ | ⟨t, ht, hp', _, rfl⟩
  · exact hi hs ht
  · exact mix s hs h t ht hp'
  · exact fun d => mix t ht g s hs hp d.symm
  · exact not_disjoint_iff.mpr ⟨p, mem_insert_self _ _, mem_insert_self _ _⟩

theorem weightExchange (hr : r p < r q) (hp : p ∉ s) (hq : q ∈ s) :
    ∑ i ∈ insert p (s.erase q), r i < ∑ i ∈ s, r i := by
  rw [sum_insert (by simp [hp]), ← add_sum_erase s _ hq]
  exact add_lt_add_left hr _

theorem shiftLowers (hr : r p < r q) (hs : s ∈ A) (hp : p ∉ s) (hq : q ∈ s)
    (hm : insert p (s.erase q) ∉ A) :
    weight r (shift p q A) < weight r A := by
  have hne : p ≠ q := fun e => hp (e ▸ hq)
  let f := fun t => if UV.compress {p} {q} t ∈ A then t else UV.compress {p} {q} t
  have he : A.image f = shift p q A := by
    apply eq_of_subset_of_card_le _ ((shiftCard _ _ _).le.trans ?_)
    · intro t ht
      obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
      unfold f
      split
      · exact UV.mem_compression.mpr (.inl ⟨hu, by assumption⟩)
      · exact UV.compress_mem_compression hu
    · rw [card_image_of_injOn]
      intro u hu v hv e
      unfold f at e
      split at e <;> split at e
      · exact e
      · rename_i _ h
        exact (h (e ▸ hu)).elim
      · rename_i _ h _
        exact (h (e.symm ▸ hv)).elim
      · exact UV.compress_injOn (s := A)
          (mem_filter.mpr ⟨hu, by assumption⟩) (mem_filter.mpr ⟨hv, by assumption⟩) e
  have hj : Set.InjOn f (A : Set (Finset α)) :=
    card_image_iff.mp (he ▸ shiftCard p q A)
  unfold weight
  rw [← he, sum_image hj]
  apply sum_lt_sum
  · intro u hu
    unfold f
    split
    · exact le_rfl
    · rename_i ht
      have hh : p ∉ u ∧ q ∈ u := by
        by_contra h
        exact ht (by simpa only [UV.compress, disjoint_singleton_left,
          singleton_subset_iff, ite_eq_right h] using hu)
      rw [moveEq hne hh.1 hh.2]
      exact (weightExchange hr hh.1 hh.2).le
  · exact ⟨s, hs, by simpa [f, moveEq hne hp hq, hm] using weightExchange hr hp hq⟩

/-- Reach a shifted family of the same size while preserving an invariant. -/
theorem reachShifted [Fintype α] (r : α → ℕ) (U : Finset α)
    (P : Finset (Finset α) → Prop) (hP : P A)
    (step : ∀ F, P F → ∀ p ∈ U, ∀ q ∈ U, r p < r q → P (shift p q F)) :
    ∃ F, #F = #A ∧ P F ∧ shifted r U F := by
  classical
  let V := univ.filter fun F : Finset (Finset α) => #F = #A ∧ P F
  have hV : V.Nonempty := ⟨A, by simp [V, hP]⟩
  obtain ⟨F, hF, hmin⟩ := V.exists_min_image (weight r) hV
  obtain ⟨hc, hf⟩ := (mem_filter.mp hF).2
  refine ⟨F, hc, hf, ?_⟩
  intro p hp q hq hr s hs hp' hq'
  by_contra hn
  exact (shiftLowers hr hs hp' hq' hn).not_ge (hmin _ (mem_filter.mpr
    ⟨mem_univ _, (shiftCard _ _ _).trans hc, step F hf p hp q hq hr⟩))

end BooleanFourierAndSunflowers.Family
