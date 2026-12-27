import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ArtinPrimeDistribution.SplitFibres

/-- Uniqueness in a compositum written as the injectivity of restriction. -/
theorem central {G A B : Type} [Group G] [Group A] [CommGroup B]
    (f : G →* A) (g : G →* B)
    (inj : Function.Injective fun x => (f x, g x)) (x : G) (hx : f x = 1)
    (y : G) : y*x = x*y := by
  apply inj
  simp [hx, mul_comm (g y)]

theorem singleton {G A B : Type} [Group G] [Group A] [Group B] [Fintype G]
    (f : G →* A) (g : G →* B) [DecidableEq A] [DecidableEq B]
    (inj : Function.Injective fun x => (f x, g x)) (a : B) :
    (Finset.univ.filter fun x => f x = 1 ∧ g x = a).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  exact inj (Prod.ext (hx.1.trans hy.1.symm) (hx.2.trans hy.2.symm))

/-- Pigeonhole step for a rank-r box with entries from 0 to b-1. -/
theorem collision {G : Type} [Fintype G] (r b : ℕ)
    (f : (Fin r → Fin b) → G) (h : Fintype.card G < b^r) :
    ∃ x y, x ≠ y ∧ f x = f y := by
  by_contra! hh
  have hi : Function.Injective f := fun {_ _} he => by
    by_contra hne
    exact hh _ _ hne he
  have he := Fintype.card_le_of_injective f hi
  simp at he
  exact h.not_ge he

/-- The common index equals one precisely when the reduction is surjective. -/
theorem index_one {G : Type} [Group G] [Fintype G] (H : Subgroup G) :
    H.index = 1 ↔ H = ⊤ := by
  exact Subgroup.index_eq_one

/-- Existence of a crossing divisor prevents a smooth large index from escaping. -/
theorem crossing (s : Finset ℕ) (z D : ℕ) (hD : 1 ≤ D)
    (hs : ∀ p ∈ s, p ≤ z) (h : D < ∏ p ∈ s, p) :
    ∃ t ⊆ s, D < ∏ p ∈ t, p ∧ ∏ p ∈ t, p ≤ D*z := by
  induction s using Finset.induction_on with
  | empty => simp at h; omega
  | @insert p s hp ih =>
    by_cases hc : D < ∏ q ∈ s, q
    · obtain ⟨t, ht, hl, hu⟩ := ih (fun q hq => hs q (Finset.mem_insert_of_mem hq)) hc
      exact ⟨t, ht.trans (Finset.subset_insert _ _), hl, hu⟩
    · refine ⟨insert p s, le_rfl, h, ?_⟩
      rw [Finset.prod_insert hp, mul_comm]
      exact Nat.mul_le_mul (le_of_not_gt hc) (hs p (Finset.mem_insert_self _ _))

/-- The local rational mass of a split collection of independent fibres. -/
theorem euler (s : Finset ℕ) (t : ℕ → ℚ) :
    ∏ p ∈ s, (1 - t p) =
      ∑ a ∈ s.powerset, (-1 : ℚ)^a.card * ∏ p ∈ a, t p := by
  simp_rw [sub_eq_add_neg, add_comm (1 : ℚ)]
  rw [Finset.prod_add]
  simp [Finset.prod_neg]

end ArtinPrimeDistribution.SplitFibres
