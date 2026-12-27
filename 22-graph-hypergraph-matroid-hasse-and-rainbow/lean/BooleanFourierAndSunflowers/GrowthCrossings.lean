module
public import Mathlib.Combinatorics.Additive.Energy
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BooleanFourierAndSunflowers.Growth
open Finset
open scoped Pointwise

variable {α β : Type*} [DecidableEq α]

def weight (p : ℝ) (V S : Finset α) : ℝ := p ^ #S * (1 - p) ^ #(V \ S)

theorem contains_weight (p : ℝ) {T V : Finset α} (ht : T ⊆ V) :
    (∑ S ∈ V.powerset, if T ⊆ S then weight p V S else 0) = p ^ #T := by
  let q := fun i => if i ∈ T then (0 : ℝ) else 1 - p
  have he : ∏ i ∈ V, (p + q i) = p ^ #T := by
    rw [← prod_sdiff ht, prod_eq_one (s := V \ T) (f := fun i => p + q i)
      (fun i hi => by simp [q, (mem_sdiff.mp hi).2]), one_mul, ← prod_const]
    exact prod_congr rfl fun i hi => by simp [q, hi]
  rw [← he, prod_add (fun _ => p) q]
  refine sum_congr rfl fun S _ => ?_
  by_cases h : T ⊆ S
  · rw [ite_eq_left h, weight, prod_const, ← prod_const (1 - p)]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    have hi' : i ∉ T := fun hi' => (mem_sdiff.mp hi).2 (h hi')
    simp [q, hi']
  rw [ite_eq_right h]
  obtain ⟨i, hi, hn⟩ := not_subset.mp h
  rw [prod_eq_zero (s := V \ S) (f := q) (mem_sdiff.mpr ⟨ht hi, hn⟩) (by simp [q, hi]), mul_zero]

theorem sample_count (p : ℝ) (V : Finset α) (F : Finset β) (ends : β → Finset α)
    (d : ℕ) (h : ∀ x ∈ F, ends x ⊆ V ∧ #(ends x) = d) :
    (∑ S ∈ V.powerset, weight p V S * #{x ∈ F | ends x ⊆ S}) = #F * p ^ d := by
  calc
    _ = ∑ S ∈ V.powerset, ∑ x ∈ F, if ends x ⊆ S then weight p V S else 0 := by
      refine sum_congr rfl fun S _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ _ ∈ F, p ^ d := by
      rw [sum_comm]
      exact sum_congr rfl fun x hx => by rw [contains_weight p (h x hx).1, (h x hx).2]
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem sample_vertices (p : ℝ) (V : Finset α) :
    (∑ S ∈ V.powerset, weight p V S * S.card) = #V * p := by
  have h := sample_count p V V (fun x => {x}) 1 (fun x hx => ⟨singleton_subset_iff.mpr hx,
    card_singleton x⟩)
  rw [pow_one] at h
  rw [← h]
  refine sum_congr rfl fun S hs => ?_
  have he : V.filter (fun x => ({x} : Finset α) ⊆ S) = S := by
    ext x
    rw [mem_filter, singleton_subset_iff, and_iff_right_of_imp (fun hx => mem_powerset.mp hs hx)]
  rw [he]

/-- If two edges cross, include an event in X. Distinct events may use the same four vertices.
The geometric input only concerns crossing-free edge sets on at least three vertices. -/
theorem delete_crossings (V : Finset α) (E : Finset (Finset α)) (X : Finset β)
    (l r : β → Finset α) (he : ∀ e ∈ E, #e = 2)
    (euler : ∀ U ⊆ V, 3 ≤ #U → ∀ F ⊆ E, (∀ e ∈ F, e ⊆ U) →
      (∀ x ∈ X, l x ∈ F → r x ∉ F) → #F ≤ 3 * #U - 6)
    {S : Finset α} (hs : S ⊆ V) :
    #{e ∈ E | e ⊆ S} ≤ 3 * #S + #{x ∈ X | l x ∪ r x ⊆ S} := by
  let D := E.filter fun e => e ⊆ S
  let Y := X.filter fun x => l x ∪ r x ⊆ S
  let F := D \ Y.image l
  have hf : F ⊆ E := sdiff_subset.trans (filter_subset ..)
  have hv : ∀ e ∈ F, e ⊆ S := fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2
  have hx : ∀ x ∈ X, l x ∈ F → r x ∉ F := by
    intro x hxl hl hr
    have hy : x ∈ Y := mem_filter.mpr ⟨hxl, union_subset (hv _ hl) (hv _ hr)⟩
    exact (mem_sdiff.mp hl).2 (mem_image_of_mem _ hy)
  have hb : #F ≤ 3 * #S := by
    by_cases h : 3 ≤ #S
    · exact (euler S hs h F hf hv hx).trans (Nat.sub_le ..)
    have hf' : F ⊆ S.powersetCard 2 := fun e he' =>
      mem_powersetCard.mpr ⟨hv _ he', he e (hf he')⟩
    refine (card_le_card hf').trans ?_
    rw [card_powersetCard]
    rcases lt_or_eq_of_le (show #S ≤ 2 by omega) with h | h
    · rw [Nat.choose_eq_zero_of_lt h]; exact Nat.zero_le _
    · rw [h]; decide
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add hb card_image_le)

theorem crossing_number (V : Finset α) (E : Finset (Finset α)) (X : Finset β)
    (l r : β → Finset α) (he : ∀ e ∈ E, e ⊆ V ∧ #e = 2)
    (hx : ∀ x ∈ X, l x ∈ E ∧ r x ∈ E ∧ Disjoint (l x) (r x))
    (euler : ∀ U ⊆ V, 3 ≤ #U → ∀ F ⊆ E, (∀ e ∈ F, e ⊆ U) →
      (∀ x ∈ X, l x ∈ F → r x ∉ F) → #F ≤ 3 * #U - 6)
    (hd : 4 * #V ≤ #E) :
    #E ^ 3 ≤ 64 * #V ^ 2 * #X := by
  rcases V.eq_empty_or_nonempty with hv | hv
  · subst V
    have he' : E = ∅ := eq_empty_iff_forall_notMem.mpr fun e h => by
      have := card_le_card (he e h).1
      rw [(he e h).2, card_empty] at this
      omega
    simp [he']
  have hv' : (0 : ℝ) < #V := by exact_mod_cast hv.card_pos
  have hd' : (4 : ℝ) * #V ≤ #E := by exact_mod_cast hd
  have he' : (0 : ℝ) < #E := (by positivity : (0 : ℝ) < 4 * #V).trans_le hd'
  let p : ℝ := 4 * #V / #E
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : 0 ≤ 1 - p := sub_nonneg.mpr ((div_le_iff₀ he').mpr (by rw [one_mul]; exact hd'))
  have hu : ∀ x ∈ X, l x ∪ r x ⊆ V ∧ #(l x ∪ r x) = 4 := by
    intro x h
    obtain ⟨hl, hr, hd⟩ := hx x h
    exact ⟨union_subset (he _ hl).1 (he _ hr).1, by
      rw [card_union_of_disjoint hd, (he _ hl).2, (he _ hr).2]⟩
  have hmain : (#E : ℝ) * p ^ 2 ≤ 3 * (#V * p) + #X * p ^ 4 := by
    rw [← sample_count p V E id 2 he, ← sample_count p V X (fun x => l x ∪ r x) 4 hu,
      ← sample_vertices, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun S hs => ?_
    rw [mul_left_comm (3 : ℝ), ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (show 0 ≤ weight p V S by unfold weight; positivity)
    exact_mod_cast delete_crossings V E X l r (fun e h => (he e h).2) euler (mem_powerset.mp hs)
  have res : (#E : ℝ) ^ 3 ≤ 64 * #V ^ 2 * #X := by
    unfold p at hmain
    field_simp at hmain
    linarith only [hmain]
  exact_mod_cast res

end BooleanFourierAndSunflowers.Growth
