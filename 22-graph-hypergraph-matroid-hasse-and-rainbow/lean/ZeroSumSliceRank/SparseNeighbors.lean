module
public import Mathlib

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Finset
namespace ZeroSumSliceRank

variable {A : Type*} [DecidableEq A]

theorem thin_out (D : Finset A) (v : A → Finset A) (b : ℕ) (h : ∀ x ∈ D, (v x).card ≤ b) :
    ∃ T ⊆ D, (∀ x ∈ T, ∀ y ∈ T, x ≠ y → y ∉ v x) ∧ D.card ≤ T.card * (2*b+1) := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with rfl | hD
    · exact ⟨∅, by simp⟩
    let u := fun x => D.filter fun y => x ∈ v y
    have hsmall : ∃ x ∈ D, (u x).card ≤ b := by
      apply exists_le_of_sum_le hD (g := fun _ => b)
      unfold u
      simp only [card_filter]
      rw [sum_comm]
      apply sum_le_sum
      intro x hx
      rw [← card_filter]
      exact (card_le_card (show (D.filter (· ∈ v x)) ⊆ v x from
        fun _ ha => (mem_filter.mp ha).2)).trans (h x hx)
    obtain ⟨x, hx, hu⟩ := hsmall
    let s := insert x (u x ∪ v x)
    have hxs : x ∈ s := mem_insert_self ..
    have hs : s.card ≤ 2*b+1 := by
      have := card_insert_le x (u x ∪ v x)
      have := card_union_le (u x) (v x)
      have := h x hx
      unfold s
      omega
    have hlt : SDiff.sdiff D s ⊂ D :=
      ⟨sdiff_subset, fun e => (mem_sdiff.mp (e hx)).2 hxs⟩
    obtain ⟨T, ht, hv, hn⟩ := ih _ hlt fun y hy => h y (sdiff_subset hy)
    have hxt : x ∉ T := fun e => (mem_sdiff.mp (ht e)).2 hxs
    refine ⟨insert x T, insert_subset hx (ht.trans sdiff_subset), ?_, ?_⟩
    · intro a ha c hc hne
      rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hc with rfl | hc'
      · exact (hne rfl).elim
      · exact fun e => (mem_sdiff.mp (ht hc')).2 (mem_insert_of_mem (mem_union_right _ e))
      · exact fun e => (mem_sdiff.mp (ht ha')).2 (mem_insert_of_mem
          (mem_union_left _ (mem_filter.mpr ⟨sdiff_subset (ht ha'), e⟩)))
      exact hv a ha' c hc' hne
    rw [card_insert_of_notMem hxt, Nat.succ_mul]
    exact card_le_card_sdiff_add_card.trans (Nat.add_le_add hn hs)

theorem extract_distinct {B : Type*} [DecidableEq B] (D : Finset A) (f : A → B)
    (T : Finset B) (hT : T ⊆ D.image f) :
    ∃ S ⊆ D, Set.InjOn f S ∧ S.image f = T := by
  classical
  rcases D.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · simp at hT
    exact ⟨∅, by simp [hT]⟩
  let : Nonempty A := ⟨x⟩
  choose! g hg he using fun y hy => mem_image.mp (hT (x := y) hy)
  refine ⟨T.image g, image_subset_iff.mpr hg, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hb
    rw [he _ hu, he _ hv] at hab
    exact congrArg g hab
  rw [image_image]
  exact (image_congr (fun y hy => he y hy)).trans image_id

end ZeroSumSliceRank
