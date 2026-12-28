import Mathlib.Data.Fintype.Sigma
import LabuteMildnessAndTameGaloisSystems.LmtLetterBijection
import LabuteMildnessAndTameGaloisSystems.LmtDefectBijection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A J : Type} {w : A → ℕ} {W : J → List A}

theorem boundary_count [Fintype A] [Fintype J] (h : Separated W) (hw : ∀ a, 0 < w a)
    (n : ℕ) :
    Nat.card (Slice w W n) + (∑ i, Nat.card (Shifted w W n (weight w (W i)))) =
    Nat.card (EmptyAt n) + ∑ a, Nat.card (Shifted w W n (w a)) := by
  have : Finite (Slice w W n) := slice_finite hw W n
  have : ∀ d, Finite (Shifted w W n d) := fun _ => shifted_finite hw W n _
  let : ∀ d, Fintype (Shifted w W n d) := fun _ => Fintype.ofFinite _
  have left := Equiv.ofBijective _ (defect_bijection (w := w) (n := n) h)
  have right := Equiv.ofBijective _ (letter_bijection (w := w) (n := n) h)
  have e := Nat.card_congr (left.trans right.symm)
  rwa [Nat.card_sum,Nat.card_sum,Nat.card_sigma,Nat.card_sigma] at e

end LabuteMildnessAndTameGaloisSystems

end
