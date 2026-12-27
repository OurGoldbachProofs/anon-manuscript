import IntegerSumProductAdelicSystems.IspTree
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace IntegerSumProductAdelicSystems

def linked {X L M : Type*} (f : X → L) (g : X → M) (x y : X) : Prop :=
  Relation.EqvGen (fun a b => f a = f b ∨ g a = g b) x y

theorem common_label {X L M K : Type*} (f : X → L) (g : X → M) (k : X → K)
    (hf : ∀ a b, f a = f b → k a = k b) (hg : ∀ a b, g a = g b → k a = k b)
    {x y : X} (he : linked f g x y) : k x = k y := by
  induction he with
  | rel a b h => exact h.elim (hf a b) (hg a b)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

theorem small_fibers {X Y : Type*} [DecidableEq Y] (S : Finset X) (f : X → Y) (R : ℕ) :
    (S.filter fun x => (S.filter fun y => f y = f x).card ≤ R).card ≤ R * (S.image f).card := by
  apply Finset.card_le_mul_card_image_of_maps_to (f := f)
  · intro x hx
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hx).1
  intro z _
  by_cases hv : (S.filter fun y => f y = z).card ≤ R
  · exact le_trans (Finset.card_le_card (fun x hx => by
      obtain ⟨h,e⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,e⟩)) hv
  · apply le_trans _ (Nat.zero_le R)
    apply le_of_eq
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨h,e⟩ := Finset.mem_filter.mp hx
    apply hv
    rw [← e]
    exact (Finset.mem_filter.mp h).2

theorem refinement_budget {ι : Type*} (states : Finset ι) (ε κ L : ℝ)
    (lost spent stopped : ι → ℝ)
    (he : 0 ≤ ε) (hl : 0 ≤ L) (hk : 0 < κ)
    (hstep : ∀ i ∈ states, κ * lost i ≤ κ * ε * spent i + 4 * L * stopped i)
    (ht : (∑ i ∈ states, stopped i) ≤ 1) (B : ℝ) (hs : (∑ i ∈ states, spent i) ≤ B) :
    (∑ i ∈ states, lost i) ≤ ε * B + 4 * L / κ := by
  have h := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at h
  have h₁ := mul_le_mul_of_nonneg_left hs (mul_nonneg hk.le he)
  have h₂ := mul_le_mul_of_nonneg_left ht (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hl)
  apply le_of_mul_le_mul_left _ hk
  rw [mul_add, mul_div_cancel₀ _ hk.ne', ← mul_assoc]
  rw [mul_one] at h₂
  exact h.trans (add_le_add h₁ h₂)

theorem growth_chain (n L : ℕ) (a : ℕ → ℕ) (h : ℕ) (h₀ : a 0 = 1)
    (hs : ∀ i < h, n * a i ≤ L * a (i+1)) : n^h ≤ L^h * a h := by
  induction h with
  | zero => simp [h₀]
  | succ h ih =>
    have e := ih fun i hi => hs i (Nat.lt_succ_of_lt hi)
    rw [pow_succ, pow_succ]
    calc
      _ ≤ _ := Nat.mul_le_mul_right n e
      _ = L ^ h * (n * a h) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (hs h (Nat.lt_succ_self h))
      _ = _ := by ring

theorem asymmetric_iteration (n L h : ℕ) (a b : ℕ → ℕ)
    (ha : a 0 = 1) (hb : b 0 = 1)
    (hs : ∀ i < h, ∀ j < h, n*a i ≤ L*a (i+1) ∨ n*b j ≤ L*b (j+1)) :
    n^h ≤ L^h * max (a h) (b h) := by
  by_cases H : ∀ i < h, n*a i ≤ L*a (i+1)
  · exact (growth_chain n L a h ha H).trans (Nat.mul_le_mul_left _ (le_max_left _ _))
  push Not at H
  obtain ⟨i,hi,he⟩ := H
  have h' := growth_chain n L b h hb (fun j hj => (hs i hi j hj).resolve_left (not_le_of_gt he))
  exact h'.trans (Nat.mul_le_mul_left _ (le_max_right _ _))

end IntegerSumProductAdelicSystems
