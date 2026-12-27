module
public import Mathlib

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Finset
namespace ZeroSumSliceRank

variable {R A J : Type*} [CommRing R]

def ComparableDiv (R : Type*) [CommRing R] : Prop := ∀ a b : R, a ∣ b ∨ b ∣ a

theorem field_chain (K : Type*) [Field K] : ComparableDiv K := by
  intro a b
  by_cases h : a = 0
  · exact Or.inr (h ▸ dvd_zero b)
  exact Or.inl (isUnit_iff_ne_zero.mpr h).dvd

theorem local_chain (p r : ℕ) [hp : Fact p.Prime] : ComparableDiv (ZMod (p ^ r)) := by
  let : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
  have unit (a : ℕ) (ha : ¬p ∣ a) : IsUnit (a : ZMod (p ^ r)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr ((hp.out.coprime_iff_not_dvd.mpr ha).symm.pow_right r)
  have aux (a b : ℕ) :
      (a : ZMod (p ^ r)) ∣ b ∨ (b : ZMod (p ^ r)) ∣ a := by
    induction a using Nat.strong_induction_on generalizing b with
    | ind a ih =>
      by_cases hz : a = 0
      · simp [hz]
      by_cases ha : p ∣ a
      · by_cases hb : p ∣ b
        · obtain ⟨c, hc⟩ := ha
          obtain ⟨d, hd⟩ := hb
          have lt : c < a := by
            rw [hc]
            exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero (by grind)) hp.out.one_lt
          rw [hc, hd, Nat.cast_mul, Nat.cast_mul]
          exact (ih c lt d).imp (mul_dvd_mul_left _) (mul_dvd_mul_left _)
        exact Or.inr (unit b hb).dvd
      exact Or.inl (unit a ha).dvd
  intro a b
  simpa using aux a.val b.val

theorem common_pivot (hc : ComparableDiv R) (v : A → R) (s : Finset A)
    (hs : s.Nonempty) : ∃ a ∈ s, ∀ b ∈ s, v a ∣ v b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a s _ ih =>
    by_cases h : s.Nonempty
    · obtain ⟨b, hb, hdiv⟩ := ih h
      rcases hc (v a) (v b) with hab | hba
      · exact ⟨a, mem_insert_self .., fun c h' => (mem_insert.mp h').elim
          (fun e => e ▸ dvd_refl _) (fun e => hab.trans (hdiv c e))⟩
      exact ⟨b, mem_insert_of_mem hb, fun c h' => (mem_insert.mp h').elim
          (fun e => e.symm ▸ hba) (hdiv c)⟩
    simp [not_nonempty_iff_eq_empty.mp h]

/-- Eliminate a row at a time. The surviving diagonal entries keep their exact values. -/
theorem pivot_weights (hc : ComparableDiv R) (s : Finset A) (t : Finset J)
    (v : J → A → R) :
    ∃ u ⊆ s, ∃ w : A → R, s.card ≤ u.card + t.card ∧
      (∀ a ∈ u, w a = 1) ∧ ∀ j ∈ t, ∑ a ∈ s, w a * v j a = 0 := by
  classical
  induction t using Finset.induction_on generalizing s v with
  | empty => exact ⟨s, Subset.rfl, fun _ => 1, by simp⟩
  | @insert j t hj ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · subst s
      exact ⟨∅, Subset.rfl, fun _ => 1, by simp⟩
    obtain ⟨a, ha, hd⟩ := common_pivot hc (v j) s h
    choose! c hc' using hd
    obtain ⟨u, hu, w, hn, hw, he⟩ := ih (s.erase a) (fun k x => v k x - c x * v k a)
    let y := -(∑ x ∈ s.erase a, w x * c x)
    refine ⟨u, hu.trans (erase_subset ..), Function.update w a y, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hj]
      have := card_erase_add_one ha
      omega
    · intro x hx
      rw [Function.update_of_ne (mem_erase.mp (hu hx)).1, hw x hx]
    intro k hk
    rw [← sum_erase_add _ _ ha, Function.update_self]
    have e : (∑ x ∈ s.erase a, Function.update w a y x * v k x) =
        ∑ x ∈ s.erase a, w x * v k x := by
      apply sum_congr rfl
      intro x hx
      rw [Function.update_of_ne (mem_erase.mp hx).1]
    rw [e, show y = _ from rfl, neg_mul, ← sub_eq_add_neg, sum_mul, ← sum_sub_distrib]
    simp only [mul_assoc, ← mul_sub]
    rcases mem_insert.mp hk with rfl | hk
    · apply sum_eq_zero
      intro x hx
      rw [hc' x (mem_of_mem_erase hx), mul_comm (v k a), sub_self, mul_zero]
    exact he k hk

end ZeroSumSliceRank
