module
public import BooleanFourierAndSunflowers.FlowerRemnants
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BooleanFourierAndSunflowers.Flower

open Finset
variable {α : Type*} [DecidableEq α]


variable {β : Type*} [DecidableEq β] [Fintype α] [Fintype β]
variable {F : Finset (Finset α)} {κ w d : ℕ}

/-- The cost of a remnant is paid by the decrease of a star. -/
theorem pay_packet (h : Spread F κ) (hk : 64 * Fintype.card β ≤ κ)
    (χ : α → β) (R : Finset α) (hd : d ≤ #R) :
    2^(4*d) * (4^d * #(undo χ R ×ˢ star F R)) ≤ #F := by
  rw [card_product]
  calc
    _ ≤ 2^(4*d) * (4^d * (Fintype.card β ^ #R * #(star F R))) := by
      gcongr
      exact undo_card _ _
    _ = 64^d * (Fintype.card β ^ #R * #(star F R)) := by
      rw [pow_mul,← mul_assoc,← mul_pow]
      rfl
    _ ≤ 64^(#R) * (Fintype.card β ^ #R * #(star F R)) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hd)
    _ = (64 * Fintype.card β)^#R * #(star F R) := by rw [mul_pow,mul_assoc]
    _ ≤ κ^#R * #(star F R) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk _)
    _ ≤ _ := h R

theorem packets_card (h : Spread F κ) (hk : 64 * Fintype.card β ≤ κ)
    (S : Finset β) (b : β) (d : ℕ) (χ : α → β) :
    4^d * #(packets F S b d χ) ≤ #F := by
  let L := candidates F (draw S χ) (draw (insert b S) χ) (4*d)
  let T := L.powerset.filter (fun R => d ≤ #R)
  let cost := fun R => undo χ R ×ˢ star F R
  have ht : #T ≤ 2^(4*d) := calc
    #T ≤ #L.powerset := card_filter_le _ _
    _ = 2^#L := card_powerset _
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (candidates_card _ _ _ _)
  apply Nat.le_of_mul_le_mul_left _ (Nat.one_le_pow (4*d) 2 (by decide))
  calc
    _ ≤ 2^(4*d) * (4^d * ∑ R ∈ T, #(cost R)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ card_biUnion_le)
    _ = ∑ R ∈ T, 2^(4*d) * (4^d * #(cost R)) := by rw [mul_sum,mul_sum]
    _ ≤ ∑ _R ∈ T, #F := sum_le_sum fun R hr => pay_packet h hk χ R (mem_filter.mp hr).2
    _ = #T * #F := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ ht

/-- A new color either leaves a previously large obstruction or has a short code. -/
theorem one_step (h : Spread F κ) (hk : 64 * Fintype.card β ≤ κ)
    {S : Finset β} {b : β} (hb : b ∉ S) (hd : 1 ≤ d) :
    4^d * #(tail F (insert b S) d) ≤ 4^d * #(tail F S (4*d)) + #(tail F S 1) := by
  apply (Nat.mul_le_mul_left _ ((card_le_card (tail_cover F hb hd)).trans
    (card_union_le _ _))).trans
  rw [mul_add]
  apply Nat.add_le_add_left
  calc
    _ ≤ 4^d * ∑ χ ∈ misses F S, #(packets F S b d χ) :=
      Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ χ ∈ misses F S, 4^d * #(packets F S b d χ) := mul_sum _ _ _
    _ ≤ ∑ _χ ∈ misses F S, #F := sum_le_sum fun χ _ => packets_card h hk S b d χ
    _ = _ := by rw [tail_one,card_product]; simp

theorem four_power (d : ℕ) : 4*d ≤ 4^d := by
  induction d with
  | zero => decide
  | succ i ih =>
    rw [pow_succ]
    cases i with
    | zero => decide
    | succ i => omega

theorem double_decay {a b c N t : ℕ} (hstep : 4^d * a ≤ 4^d * b + c)
    (hb : 2^t * (4*d) * b ≤ N) (hc : 2^t * 1 * c ≤ N) :
    2^(t+1) * d * a ≤ N := by
  have h : (4*d) * a ≤ (4*d) * b + c := by
    by_cases he : a ≤ b
    · exact (Nat.mul_le_mul_left _ he).trans (Nat.le_add_right _ _)
    have hs := Nat.mul_le_mul_right (a-b) (four_power d)
    rw [Nat.mul_sub,Nat.mul_sub] at hs
    omega
  have h' : 2^t * (4*d) * a ≤ 2^t * (4*d) * b + 2^t * 1 * c := by
    simpa only [mul_one,mul_add,mul_assoc] using Nat.mul_le_mul_left (2^t) h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
  calc
    _ = 2^t * (4*d) * a := by ring
    _ ≤ _ := h'.trans ((Nat.add_le_add hb hc).trans (by omega))

/-- Uniform rank tail after exposing t colors. All counts use the common
denominator given by the number of colorings times the size of the family. -/
theorem tail_decay (hu : Uniform F w) (h : Spread F κ) (hk : 64 * Fintype.card β ≤ κ)
    (S : Finset β) (hd : 1 ≤ d) :
    2^#S * d * #(tail F S d) ≤ w * (Fintype.card (α → β) * #F) := by
  classical
  induction S using Finset.induction_on generalizing d with
  | empty =>
    rw [card_empty, pow_zero, one_mul]
    by_cases hle : d ≤ w
    · apply Nat.mul_le_mul hle
      apply (card_filter_le _ _).trans
      rw [card_product,card_univ]
    have he : tail F (∅ : Finset β) d = ∅ := by
      by_contra hh
      obtain ⟨⟨χ,A⟩,hp⟩ := nonempty_iff_ne_empty.mpr hh
      obtain ⟨ha,hhard⟩ := mem_tail.mp hp
      exact hle ((hhard A ha subset_union_left).trans
        ((card_le_card sdiff_subset).trans (hu A ha).le))
    rw [he,card_empty,mul_zero]
    exact Nat.zero_le _
  | @insert b S hb ih =>
    rw [card_insert_of_notMem hb]
    exact double_decay (one_step h hk hb hd) (ih (show 1 ≤ 4*d by omega)) (ih le_rfl)

/-- Hitting bound, as an exact inequality of finite counts. -/
theorem hitting (hu : Uniform F w) (hn : F.Nonempty) (h : Spread F κ)
    (hk : 64 * Fintype.card β ≤ κ) (S : Finset β) :
    2^#S * #(misses F S) ≤ w * Fintype.card (α → β) := by
  have hs := tail_decay hu h hk S (d := 1) le_rfl
  rw [tail_one,card_product,mul_one,← mul_assoc,← mul_assoc] at hs
  exact Nat.le_of_mul_le_mul_right hs (card_pos.mpr hn)

end BooleanFourierAndSunflowers.Flower
