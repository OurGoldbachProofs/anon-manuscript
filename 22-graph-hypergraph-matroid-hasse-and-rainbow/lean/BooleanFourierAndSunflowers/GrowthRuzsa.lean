module
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
public import Mathlib.Combinatorics.Additive.RuzsaCovering
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Data.Rat.Cast.Order

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BooleanFourierAndSunflowers.Growth
open Finset
open scoped Pointwise

section Groups
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A B : Finset G}

theorem triangle (A B C : Finset G) :
    A.card * (B - C).card ≤ (A - B).card * (A - C).card := by
  simpa only [Nat.mul_comm #A, ← neg_sub A B, ← neg_sub A C, card_neg] using
    ruzsa_triangle_inequality_sub_sub_sub B A C

theorem covering (hA : A.Nonempty) (B : Finset G) :
    ∃ T ⊆ B, (T.card : ℝ) ≤ (A + B).card / (A.card : ℝ) ∧ B ⊆ T + A - A := by
  have ha : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  obtain ⟨T, ht, h, h'⟩ := ruzsa_covering_add (A := B) (K := (A + B).card / (A.card : ℝ))
    hA (by rw [add_comm B, div_mul_cancel₀ _ ha.ne'])
  exact ⟨T, ht, h, by simpa only [sub_eq_add_neg, add_assoc] using h'⟩

theorem petridis (C : Finset G)
    (hmin : ∀ A' ⊆ A, #(A + B) * A'.card ≤ #(A' + B) * A.card) :
    #(C + A + B) * A.card ≤ #(A + B) * #(C + A) :=
  pluennecke_petridis_inequality_add C hmin

theorem pluennecke (hA : A.Nonempty) {K : ℝ}
    (h : ((A + B).card : ℝ) ≤ K * A.card) (k l : ℕ) :
    ((k • B - l • B).card : ℝ) ≤ K ^ (k + l) * A.card := by
  have h' := (NNRat.cast_le (K := ℝ)).2
    (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hA B k l)
  rw [NNRat.cast_natCast, NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_div,
    NNRat.cast_natCast, NNRat.cast_natCast] at h'
  refine h'.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity))
  exact (div_le_iff₀ (by exact_mod_cast hA.card_pos : (0 : ℝ) < A.card)).2 h

end Groups

end BooleanFourierAndSunflowers.Growth
