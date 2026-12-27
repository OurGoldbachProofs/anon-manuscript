module
public import BooleanFourierAndSunflowers.FamilyShift
public import BooleanFourierAndSunflowers.FamilyShadow

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BooleanFourierAndSunflowers.Family
open Finset
open scoped FinsetFamily

variable {α : Type*} {A B : Finset (Finset α)}
    {U : Finset α} {k : ℕ} {r : α → ℕ} {x : α}

def onLayer (U : Finset α) (k : ℕ) (A : Finset (Finset α)) : Prop :=
  A ⊆ U.powersetCard k

theorem onLayer.mem (ha : onLayer U k A) {s} (hs : s ∈ A) : s ⊆ U ∧ #s = k :=
  mem_powersetCard.mp (ha hs)

variable [DecidableEq α]

theorem onLayer.avoid (ha : onLayer U k A) (i : α) :
    onLayer (U.erase i) k (A.nonMemberSubfamily i) := by
  intro s hs
  obtain ⟨hs, hi⟩ := mem_nonMemberSubfamily.mp hs
  exact mem_powersetCard.mpr ⟨subset_erase.mpr ⟨(ha.mem hs).1, hi⟩, (ha.mem hs).2⟩

theorem onLayer.link (ha : onLayer U (k+1) A) (i : α) :
    onLayer (U.erase i) k (A.memberSubfamily i) := by
  intro s hs
  obtain ⟨hs, hi⟩ := mem_memberSubfamily.mp hs
  obtain ⟨hu, hc⟩ := ha.mem hs
  rw [card_insert_of_notMem hi] at hc
  exact mem_powersetCard.mpr ⟨subset_erase.mpr ⟨(subset_insert i s).trans hu, hi⟩,
    Nat.succ.inj hc⟩

theorem shifted.avoid (hs : shifted r U A) (i : α) :
    shifted r (U.erase i) (A.nonMemberSubfamily i) := by
  intro p hp q hq hr s h hps hqs
  obtain ⟨ha, hi⟩ := mem_nonMemberSubfamily.mp h
  obtain ⟨hpi, hpu⟩ := mem_erase.mp hp
  exact mem_nonMemberSubfamily.mpr ⟨hs p hpu q (mem_erase.mp hq).2 hr s ha hps hqs,
    by simp [Ne.symm hpi, hi]⟩

theorem shifted.link (hs : shifted r U A) (i : α) :
    shifted r (U.erase i) (A.memberSubfamily i) := by
  intro p hp q hq hr s h hps hqs
  obtain ⟨ha, hi⟩ := mem_memberSubfamily.mp h
  obtain ⟨hpi, hpu⟩ := mem_erase.mp hp
  obtain ⟨hqi, hqu⟩ := mem_erase.mp hq
  have ht := hs p hpu q hqu hr _ ha (by simp [hpi, hps]) (mem_insert_of_mem hqs)
  rw [erase_insert_of_ne hqi.symm, insert_comm] at ht
  exact mem_memberSubfamily.mpr ⟨ht, by simp [Ne.symm hpi, hi]⟩

/-- Adjacent layers used in the Bulavka–Woodroofe induction. -/
structure Joint (r : α → ℕ) (U : Finset α) (k : ℕ) (A B : Finset (Finset α)) : Prop where
  left : onLayer U k A
  right : onLayer U (k+1) B
  leftShift : shifted r U A
  rightShift : shifted r U B
  cross : ∀ s ∈ A, ∀ t ∈ B, ¬Disjoint s t
  cover : ∂ B ⊆ A

theorem Joint.avoid (h : Joint r U k A B) (x : α) :
    Joint r (U.erase x) k (A.nonMemberSubfamily x) (B.nonMemberSubfamily x) where
  left := h.left.avoid x
  right := h.right.avoid x
  leftShift := h.leftShift.avoid x
  rightShift := h.rightShift.avoid x
  cross := fun s hs t ht =>
    h.cross s (mem_nonMemberSubfamily.mp hs).1 t (mem_nonMemberSubfamily.mp ht).1
  cover := by
    intro s hs
    obtain ⟨t, ht, i, hi, rfl⟩ := mem_shadow_iff.mp hs
    obtain ⟨ht, hx⟩ := mem_nonMemberSubfamily.mp ht
    exact mem_nonMemberSubfamily.mpr ⟨h.cover (erase_mem_shadow ht hi), by simp [hx]⟩

theorem lowerSpare {s : Finset α} (hmax : ∀ i ∈ U.erase x, r i < r x)
    (h : #s < #(U.erase x)) :
    ∃ i ∈ U, i ∉ s ∧ r i < r x := by
  obtain ⟨i, hi, his⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨i, (mem_erase.mp hi).2, his, hmax i hi⟩

theorem Joint.avoidNonempty (h : Joint r U k A B) (hb : B.Nonempty) (hx : x ∈ U)
    (hmax : ∀ i ∈ U.erase x, r i < r x) (hn : k + 1 < #U) :
    (B.nonMemberSubfamily x).Nonempty := by
  obtain ⟨t, ht⟩ := hb
  by_cases hxt : x ∈ t
  · have hc : #(t.erase x) < #(U.erase x) := by
      rw [card_erase_of_mem hxt, (h.right.mem ht).2, card_erase_of_mem hx]
      omega
    obtain ⟨i, hi, hit, hir⟩ := lowerSpare hmax hc
    have hix : i ≠ x := fun he => hir.ne (congrArg r he)
    have his : i ∉ t := fun hm => hit (mem_erase.mpr ⟨hix, hm⟩)
    exact ⟨_, mem_nonMemberSubfamily.mpr ⟨h.rightShift i hi x hx hir t ht his hxt,
      by simp [Ne.symm hix]⟩⟩
  · exact ⟨_, mem_nonMemberSubfamily.mpr ⟨ht, hxt⟩⟩

theorem Joint.link (h : Joint r U (k+1) A B) (hx : x ∈ U)
    (hmax : ∀ i ∈ U.erase x, r i < r x) (hn : 2 * (k+1) + 1 < #U) :
    Joint r (U.erase x) k (A.memberSubfamily x) (B.memberSubfamily x) where
  left := h.left.link x
  right := h.right.link x
  leftShift := h.leftShift.link x
  rightShift := h.rightShift.link x
  cross := by
    intro s hs t ht hd
    have hc : #(s ∪ t) < #(U.erase x) := by
      apply (card_union_le s t).trans_lt
      rw [((h.left.link x).mem hs).2, ((h.right.link x).mem ht).2, card_erase_of_mem hx]
      omega
    obtain ⟨i, hi, hit, hir⟩ := lowerSpare hmax hc
    obtain ⟨hxs, hns⟩ := mem_memberSubfamily.mp hs
    obtain ⟨hxt, hnt⟩ := mem_memberSubfamily.mp ht
    have hix : i ≠ x := fun he => hir.ne (congrArg r he)
    have hm : i ∉ s := fun he => hit (mem_union_left _ he)
    have ht' : i ∉ t := fun he => hit (mem_union_right _ he)
    have ht := h.rightShift i hi x hx hir _ hxt (by simp [hix, ht']) (mem_insert_self _ _)
    rw [erase_insert hnt] at ht
    obtain ⟨j, hj, hj'⟩ := not_disjoint_iff.mp (h.cross _ hxs _ ht)
    rcases mem_insert.mp hj with rfl | hj
    · exact (show j ∉ insert i t by simp [Ne.symm hix, hnt]) hj'
    rcases mem_insert.mp hj' with rfl | hj'
    · exact hm hj
    · exact disjoint_left.mp hd hj hj'
  cover := by
    intro s hs
    obtain ⟨ht, hx⟩ := mem_memberSubfamily.mp (shadowLink B x hs)
    exact mem_memberSubfamily.mpr ⟨h.cover ht, hx⟩

theorem Joint.positive (h : Joint r U k A B) (hb : B.Nonempty) : 0 < k := by
  obtain ⟨t, ht⟩ := hb
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < #t by rw [(h.right.mem ht).2]; omega)
  have hs := h.cover (erase_mem_shadow ht hi)
  rw [← (h.left.mem hs).2]
  exact card_pos.mpr (nonempty_iff_ne_empty.mpr fun he =>
    h.cross _ hs t ht (by simp [he]))

theorem countDisjoint (ha : onLayer U k A) {D : Finset (Finset α)}
    (hd : onLayer U k D) (h : Disjoint A D) :
    #A + #D ≤ (#U).choose k := by
  rw [← card_union_of_disjoint h, ← card_powersetCard]
  exact card_le_card (union_subset ha hd)

theorem Joint.boundary (h : Joint r U k A B) (hn : #U = 2*k+1) :
    #A + #B ≤ (#U).choose k := by
  let D := B.image (fun t => U \ t)
  have hc : #D = #B := by
    apply card_image_of_injOn
    intro s hs t ht he
    simpa only [Finset.sdiff_sdiff_eq_self (h.right.mem hs).1, Finset.sdiff_sdiff_eq_self (h.right.mem ht).1]
      using congrArg (fun a => U \ a) he
  rw [← hc]
  apply countDisjoint h.left
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
    obtain ⟨htU, htC⟩ := h.right.mem ht
    exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset htU, hn, htC]; omega⟩
  · apply disjoint_right.mpr
    intro s hs hm
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
    exact h.cross _ hm _ ht (subset_sdiff.mp (subset_refl _)).2

theorem Joint.misses (h : Joint r U (k+1) A B) (x : α)
    (hb : (B.nonMemberSubfamily x).Nonempty) :
    #(A.memberSubfamily x) + (#(U.erase x) - (k+2)).choose k ≤ (#(U.erase x)).choose k := by
  obtain ⟨t, ht⟩ := hb
  obtain ⟨hu, hc⟩ := (h.avoid x).right.mem ht
  rw [← hc, ← card_sdiff_of_subset hu, ← card_powersetCard]
  apply countDisjoint (h.left.link x) (powersetCard_mono sdiff_subset)
  apply disjoint_left.mpr
  intro s hs hm
  obtain ⟨ht, hx⟩ := mem_nonMemberSubfamily.mp ht
  have hd := (subset_sdiff.mp (mem_powersetCard.mp hm).1).2
  apply h.cross _ (mem_memberSubfamily.mp hs).1 _ ht
  exact disjoint_left.mpr fun i hi => (mem_insert.mp hi).elim
    (fun he => he.symm ▸ hx) (fun h => disjoint_left.mp hd h)


theorem Joint.bound (h : Joint r U k A B) (hinj : Function.Injective r)
    (hb : B.Nonempty) (hn : 2*k+1 ≤ #U) :
    #A + #B + (#U - (k+1)).choose k ≤ (#U).choose k + 1 := by
  induction U using Finset.strongInductionOn generalizing k A B with
  | _ U ih =>
    rcases hn.eq_or_lt with he | hlt
    · rw [show #U - (k+1) = k by omega, Nat.choose_self]
      exact Nat.add_le_add_right (h.boundary he.symm) 1
    have hk := h.positive hb
    cases k with
    | zero => omega
    | succ k =>
      have hu : U.Nonempty := card_pos.mp (by omega)
      obtain ⟨x, hx, hmax⟩ := exists_max_image U r hu
      have hm (i) (hi : i ∈ U.erase x) : r i < r x := by
        obtain ⟨hne, hi⟩ := mem_erase.mp hi
        exact lt_of_le_of_ne (hmax i hi) (fun he => hne (hinj he))
      have hc : #U = #(U.erase x) + 1 := (card_erase_add_one hx).symm
      have hsub := erase_ssubset hx
      have hb₀ := h.avoidNonempty hb hx hm (by omega)
      have h₀ := ih _ hsub (h.avoid x) hb₀ (by omega)
      have h₁ : #(A.memberSubfamily x) + #(B.memberSubfamily x) +
          (#(U.erase x) - (k+2)).choose k ≤ (#(U.erase x)).choose k := by
        rcases (B.memberSubfamily x).eq_empty_or_nonempty with he | hb₁
        · rw [he, card_empty, Nat.add_zero]
          exact h.misses x hb₀
        have hl := h.link hx hm hlt
        have hs := ih _ hsub hl hb₁ (by omega)
        have hp := hl.positive hb₁
        cases k with
        | zero => omega
        | succ j =>
          have hp' := Nat.choose_pos (show j ≤ #(U.erase x) - (j.succ+2) by omega)
          rw [show #(U.erase x) - (j.succ+1) = (#(U.erase x) - (j.succ+2)).succ by omega,
            Nat.choose_succ_succ _ j] at hs
          simp only [Nat.succ_eq_add_one] at hs hp' ⊢
          omega
      rw [show #U - (k.succ + 1) = (#(U.erase x) - (k+2)).succ by omega,
        Nat.choose_succ_succ, hc, Nat.choose_succ_succ]
      have ha := card_memberSubfamily_add_card_nonMemberSubfamily x A
      have hb' := card_memberSubfamily_add_card_nonMemberSubfamily x B
      simp only [Nat.succ_eq_add_one, Nat.add_assoc k 1 1, Nat.reduceAdd] at h₀ h₁ ⊢
      omega

end BooleanFourierAndSunflowers.Family
