import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RciGoldbach

noncomputable section
open Finset

def hits (S : Finset ℕ) (A : ℕ → Prop) [DecidablePred A] : ℕ := (S.filter A).card

def prob (S : Finset ℕ) (A : ℕ → Prop) [DecidablePred A] : ℝ := (hits S A : ℝ) / S.card

def adv (A : ℕ → Prop) [DecidablePred A] (S₁ S₀ : Finset ℕ) : ℝ :=
  |prob S₁ A - prob S₀ A|

def uExpect (S : Finset ℕ) (f : ℕ → ℝ) : ℝ := (∑ m ∈ S, f m) / S.card

def totalWeight (S : Finset ℕ) (w : ℕ → ℝ) : ℝ := ∑ m ∈ S, w m

def wSum (S : Finset ℕ) (w f : ℕ → ℝ) : ℝ := ∑ m ∈ S, w m * f m

def wExpect (S : Finset ℕ) (w f : ℕ → ℝ) : ℝ := wSum S w f / totalWeight S w

def wHits (S : Finset ℕ) (w : ℕ → ℝ) (A : ℕ → Prop) [DecidablePred A] : ℝ :=
  ∑ m ∈ S.filter A, w m

def wProb (S : Finset ℕ) (w : ℕ → ℝ) (A : ℕ → Prop) [DecidablePred A] : ℝ :=
  wHits S w A / totalWeight S w

def wAdv (A : ℕ → Prop) [DecidablePred A] (S₁ : Finset ℕ) (w₁ : ℕ → ℝ)
    (S₀ : Finset ℕ) (w₀ : ℕ → ℝ) : ℝ := |wProb S₁ w₁ A - wProb S₀ w₀ A|

variable (A : ℕ → Prop) [DecidablePred A] (S T V : Finset ℕ)

theorem prob_nonneg : 0 ≤ prob S A := by unfold prob; positivity

theorem prob_le_one : prob S A ≤ 1 := by
  by_cases h : S.Nonempty
  · apply (div_le_iff₀ (Nat.cast_pos.mpr h.card_pos : (0 : ℝ) < S.card)).2
    rw [one_mul]
    exact Nat.cast_le.mpr (card_filter_le S A)
  · simp [prob, not_nonempty_iff_eq_empty.mp h]

theorem prob_not (h : S.Nonempty) : prob S (fun m => ¬ A m) = 1 - prob S A := by
  have e : (hits S A : ℝ) + hits S (fun m => ¬ A m) = S.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := S) A
  rw [eq_sub_iff_add_eq, add_comm, prob, prob, ← add_div, e,
    div_self (Nat.cast_ne_zero.mpr h.card_pos.ne')]

theorem adv_nonneg : 0 ≤ adv A S T := abs_nonneg _

theorem adv_comm : adv A S T = adv A T S := abs_sub_comm _ _

theorem adv_le_one : adv A S T ≤ 1 := by
  rw [adv, abs_le]
  constructor <;> linarith [prob_nonneg A S, prob_nonneg A T, prob_le_one A S, prob_le_one A T]

theorem adv_triangle : adv A S V ≤ adv A S T + adv A T V := abs_sub_le _ _ _

theorem adv_not (hs : S.Nonempty) (ht : T.Nonempty) :
    adv (fun m => ¬ A m) S T = adv A S T := by
  rw [adv, prob_not A S hs, prob_not A T ht, sub_sub_sub_cancel_left, abs_sub_comm]
  rfl

variable {P C₁ : Finset ℕ} (w f : ℕ → ℝ)

theorem hits_disjUnion (h : Disjoint P C₁) : hits (P ∪ C₁) A = hits P A + hits C₁ A := by
  unfold hits
  rw [filter_union, card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _))]

theorem wHits_disjUnion (h : Disjoint P C₁) :
    wHits (P ∪ C₁) w A = wHits P w A + wHits C₁ w A := by
  unfold wHits
  rw [filter_union, sum_union (h.mono (filter_subset _ _) (filter_subset _ _))]

theorem totalWeight_disjUnion (h : Disjoint P C₁) :
    totalWeight (P ∪ C₁) w = totalWeight P w + totalWeight C₁ w := sum_union h

theorem wSum_disjUnion (h : Disjoint P C₁) :
    wSum (P ∪ C₁) w f = wSum P w f + wSum C₁ w f := sum_union h

theorem hits_eq_of_prime_absence (h : Disjoint P C₁) (hz : hits P A = 0) :
    hits C₁ A = hits (P ∪ C₁) A := by rw [hits_disjUnion A h, hz, zero_add]

theorem wHits_eq_of_prime_absence (h : Disjoint P C₁) (hz : ∀ p ∈ P, ¬ A p) :
    wHits C₁ w A = wHits (P ∪ C₁) w A := by
  rw [wHits_disjUnion A w h, show wHits P w A = 0 by
    exact sum_eq_zero fun p hp => False.elim (hz p (mem_filter.mp hp).1 (mem_filter.mp hp).2),
    zero_add]

theorem wSum_eq_of_zero_on_primes (h : Disjoint P C₁) (hz : ∀ p ∈ P, f p = 0) :
    wSum C₁ w f = wSum (P ∪ C₁) w f := by
  rw [wSum_disjUnion w f h, show wSum P w f = 0 by
    exact sum_eq_zero fun p hp => by rw [hz p hp, mul_zero], zero_add]

end
end RciGoldbach
