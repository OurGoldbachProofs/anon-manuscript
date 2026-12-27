import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Delta

variable {I : Type} {p : ℕ}

def upper (p : ℕ) : Finset (Fin p × Fin p) :=
  Finset.univ.filter fun z => z.1 < z.2

theorem upper_card (p : ℕ) : (upper p).card = p.choose 2 := by
  rw [upper, ← Finset.univ_product_univ, Finset.card_product_filter_lt,
    Finset.card_univ, Fintype.card_fin]

theorem vandermonde_product {K : Type} [CommRing K] (f : Fin p → K) :
    (Matrix.vandermonde f).det = ∏ z ∈ upper p, (f z.2 - f z.1) := by
  rw [Matrix.det_vandermonde, upper, Finset.prod_filter, ← Finset.univ_product_univ,
    Finset.prod_product]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_filter]
  congr 1
  ext j
  simp

variable (e : Option (I × Bool) ≃ Fin p)

/-- Locate the pair of positions corresponding to the same variable. -/
def chord (i : I) : Fin p × Fin p :=
  let a := e (some (i, false))
  let b := e (some (i, true))
  if a < b then (a, b) else (b, a)

theorem chord_mem (i : I) : chord e i ∈ upper p := by
  have h : e (some (i, false)) ≠ e (some (i, true)) := e.injective.ne (by simp)
  simp only [upper, Finset.mem_filter, Finset.mem_univ, true_and, chord]
  split
  · assumption
  · exact lt_of_le_of_ne (le_of_not_gt (by assumption)) h.symm

theorem chord_left (i : I) :
    Option.map Prod.fst (e.symm (chord e i).1) = some i := by
  unfold chord
  dsimp
  split <;> simp

theorem chord_injective : Function.Injective (chord e) := by
  intro i j h
  have hi := chord_left e i
  rw [h, chord_left] at hi
  exact Option.some.inj hi.symm

variable [Fintype I]

def chords : Finset (Fin p × Fin p) := Finset.univ.image (chord e)

theorem chords_subset : chords e ⊆ upper p := by
  intro z hz
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
  exact chord_mem e i

theorem chords_card : (chords e).card = Fintype.card I := by
  rw [chords, Finset.card_image_of_injective _ (chord_injective e), Finset.card_univ]

def rest : Finset (Fin p × Fin p) := upper p \ chords e

theorem rest_card : (rest e).card = Fintype.card I * (p - 1) := by
  have hp : Fintype.card I * 2 + 1 = p := by
    simpa using Fintype.card_congr e
  rw [rest, Finset.card_sdiff_of_subset (chords_subset e), upper_card, chords_card,
    Nat.choose_two_right, ← hp, Nat.add_sub_cancel]
  calc
    _ = ((Fintype.card I * 2 + 1) * Fintype.card I) - Fintype.card I := by
      rw [← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    _ = _ := by rw [Nat.add_mul, one_mul, Nat.add_sub_cancel]; ring

end Lec.Delta
