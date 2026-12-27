module
public import Mathlib.Combinatorics.SetFamily.KruskalKatona

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BooleanFourierAndSunflowers.Family
open Finset
open scoped FinsetFamily

variable {n k : ℕ} {A : Finset (Finset (Fin n))} {B s : Finset (Fin n)} {x : Fin n}

/-- No point lies in every member. -/
def noCentre (A : Finset (Finset (Fin n))) : Prop :=
  ∀ x, ∃ s ∈ A, x ∉ s

theorem erdosKoRado (hn : 2 * k ≤ n) (hi : (A : Set (Finset (Fin n))).Intersecting)
    (hu : (A : Set (Finset (Fin n))).Sized k) : #A ≤ (n - 1).choose (k - 1) :=
  erdos_ko_rado hi hu (by omega)

/-- Delete the sets of the star missing B, then adjoin B. -/
def milner (x : Fin n) (B : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  insert B (((univ.erase x).powersetCard (#B - 1) \
    ((univ.erase x) \ B).powersetCard (#B - 1)).image (insert x))

theorem milnerCard (hx : x ∉ B) :
    #(milner x B) = (n - 1).choose (#B - 1) - (n - #B - 1).choose (#B - 1) + 1 := by
  set U := univ.erase x
  have cardU : #U = n - 1 := by simp [U]
  have sub : B ⊆ U := subset_erase.mpr ⟨subset_univ _, hx⟩
  have diff : #(U \ B) = n - #B - 1 := by rw [card_sdiff_of_subset sub, cardU]; omega
  let k := #B - 1
  let L := U.powersetCard k \ (U \ B).powersetCard k
  have out (t) (ht : t ∈ L) : x ∉ t :=
    (subset_erase.mp (mem_powersetCard.mp (mem_sdiff.mp ht).1).1).2
  have inj : Set.InjOn (insert x) (L : Set (Finset (Fin n))) := by
    intro t ht u hu he
    simpa only [erase_insert (out t ht), erase_insert (out u hu)] using
      congrArg (fun q : Finset _ => q.erase x) he
  have miss : B ∉ L.image (insert x) := by
    intro h
    obtain ⟨s, _, he⟩ := mem_image.mp h
    exact hx (he ▸ mem_insert_self x s)
  have incl : (U \ B).powersetCard k ⊆ U.powersetCard k := by
    intro t ht
    obtain ⟨h, h'⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨h.trans sdiff_subset, h'⟩
  change #(insert B (L.image (insert x))) = _
  rw [card_insert_of_notMem miss, card_image_of_injOn inj, card_sdiff_of_subset incl,
      card_powersetCard, card_powersetCard, diff, cardU]

theorem mem_milner (hx : x ∉ B) (hb : 0 < #B) :
    s ∈ milner x B ↔ s = B ∨ (x ∈ s ∧ #s = #B ∧ ¬Disjoint s B) := by
  rw [milner, mem_insert]
  apply or_congr_right
  constructor
  · intro ht
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
    obtain ⟨hu, hdis⟩ := mem_sdiff.mp hu
    obtain ⟨hu, hc⟩ := mem_powersetCard.mp hu
    refine ⟨mem_insert_self _ _, ?_, fun h => hdis ?_⟩
    · rw [card_insert_of_notMem (subset_erase.mp hu).2, hc]; omega
    · exact mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨hu, h.mono_left (subset_insert _ _)⟩, hc⟩
  · rintro ⟨h, hc, hi⟩
    have he := (card_erase_of_mem h).trans (congrArg (· - 1) hc)
    refine mem_image.mpr ⟨s.erase x, mem_sdiff.mpr ⟨mem_powersetCard.mpr
      ⟨erase_subset_erase _ (subset_univ _), he⟩, ?_⟩, insert_erase h⟩
    intro hd
    obtain ⟨a, ha, hab⟩ := not_disjoint_iff.mp hi
    have han : a ≠ x := by rintro rfl; exact hx hab
    exact (mem_sdiff.mp ((mem_powersetCard.mp hd).1 (mem_erase.mpr ⟨han, ha⟩))).2 hab

theorem milnerExtremal (hx : x ∉ B) (hb : 2 ≤ #B) :
    ((milner x B) : Set (Finset (Fin n))).Sized #B ∧
    ((milner x B) : Set (Finset (Fin n))).Intersecting ∧
    noCentre (milner x B) ∧
    #(milner x B) = (n - 1).choose (#B - 1) - (n - #B - 1).choose (#B - 1) + 1 := by
  have hB : 0 < #B := by omega
  refine ⟨?_, ?_, ?_, milnerCard hx⟩
  · intro s hs
    rcases (mem_milner hx hB).mp hs with rfl | hu
    · rfl
    · exact hu.2.1
  · intro s hs t ht
    rcases (mem_milner hx hB).mp hs with rfl | hu <;>
      rcases (mem_milner hx hB).mp ht with rfl | hv
    · simpa using (card_pos.mp hB).ne_empty
    · exact fun d => hv.2.2 d.symm
    · exact hu.2.2
    · exact not_disjoint_iff.mpr ⟨x, hu.1, hv.1⟩
  · intro a
    by_cases ha : a ∈ B
    · have hax : a ≠ x := by rintro rfl; exact hx ha
      obtain ⟨b, hb', hba⟩ := exists_mem_ne hb a
      refine ⟨insert x (B.erase a), (mem_milner hx hB).mpr (.inr ⟨mem_insert_self _ _, ?_,
        not_disjoint_iff.mpr ⟨b, mem_insert_of_mem (mem_erase.mpr ⟨hba, hb'⟩), hb'⟩⟩), by simp [hax]⟩
      rw [card_insert_of_notMem (by simp [hx]), card_erase_of_mem ha]; omega
    · exact ⟨B, mem_insert_self _ _, ha⟩

theorem milnerSharp (hk : 2 ≤ k) (hn : k < n) :
    ∃ A : Finset (Finset (Fin n)), (A : Set (Finset (Fin n))).Sized k ∧
      (A : Set (Finset (Fin n))).Intersecting ∧ noCentre A ∧
      #A = (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1 := by
  let x : Fin n := ⟨0, by omega⟩
  obtain ⟨B, hB, hc⟩ := exists_subset_card_eq
    (show k ≤ #(univ.erase x) by simp; omega)
  subst k
  exact ⟨_, milnerExtremal (subset_erase.mp hB).2 hk⟩

/-- One exception to a star forces containment in the extremal construction. -/
theorem milnerOneException (hi : (A : Set (Finset (Fin n))).Intersecting)
    (hu : (A : Set (Finset (Fin n))).Sized k) (hB : B ∈ A) (hx : x ∉ B)
    (h : ∀ t ∈ A, x ∉ t → t = B) :
    #A ≤ (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1 := by
  have hb := hu hB
  have hp : 0 < #B := card_pos.mpr (nonempty_iff_ne_empty.mpr (hi.ne_bot hB))
  rw [← hb, ← milnerCard hx]
  refine card_le_card fun s hs => (mem_milner hx hp).mpr ?_
  exact (em (x ∈ s)).elim (fun hp => .inr ⟨hp, (hu hs).trans hb.symm, hi hs hB⟩)
    (fun hn => .inl (h _ hs hn))

theorem boundaryComplement (hk : 2 ≤ k) (hn : n = 2 * k) (x : Fin n) :
    let A := (univ.erase x).powersetCard k
    (A : Set (Finset (Fin n))).Intersecting ∧ noCentre A ∧
      #A = (n - 1).choose (k - 1) ∧
      #A = (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1 := by
  let U := univ.erase x
  have hc : #U = n - 1 := by simp [U]
  have he : #(U.powersetCard k) = (n - 1).choose (k - 1) := by
    rw [card_powersetCard, hc]
    exact Nat.choose_symm_of_eq_add (by omega)
  refine ⟨?_, ?_, he, ?_⟩
  · intro s hs t ht hd
    obtain ⟨h₁, h₂⟩ := mem_powersetCard.mp hs
    obtain ⟨h₃, h₄⟩ := mem_powersetCard.mp ht
    have hh : #(s ∪ t) ≤ #U := card_le_card (union_subset h₁ h₃)
    rw [card_union_of_disjoint hd] at hh
    omega
  · intro y
    have hyo : k ≤ #(U.erase y) := by
      by_cases hy : y ∈ U
      · rw [card_erase_of_mem hy]; omega
      · rw [erase_eq_of_notMem hy]; omega
    obtain ⟨s, hs, ht⟩ := exists_subset_card_eq hyo
    exact ⟨s, mem_powersetCard.mpr ⟨(subset_erase.mp hs).1, ht⟩, (subset_erase.mp hs).2⟩
  · change #(U.powersetCard k) = _
    rw [he, show n - k - 1 = k - 1 by omega, Nat.choose_self]
    exact (Nat.sub_add_cancel (Nat.choose_pos (show k - 1 ≤ n - 1 by omega))).symm

end BooleanFourierAndSunflowers.Family
