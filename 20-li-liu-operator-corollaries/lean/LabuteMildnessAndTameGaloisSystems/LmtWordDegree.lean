import Mathlib.Data.Set.Finite.List
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.RingTheory.PowerSeries.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A J : Type}

def weight (w : A → ℕ) (s : List A) : ℕ := (s.map w).sum

theorem weight_cons (w : A → ℕ) (a : A) (s : List A) :
    weight w (a::s) = w a + weight w s := by simp [weight]

theorem weight_append (w : A → ℕ) (s t : List A) :
    weight w (s++t) = weight w s + weight w t := by simp [weight]

theorem length_bound (w : A → ℕ) (h : ∀ a, 0 < w a) (s : List A) :
    s.length ≤ weight w s := by
  induction s with
  | nil => exact le_rfl
  | cons a s ih =>
    rw [List.length_cons,weight_cons,add_comm]
    exact Nat.add_le_add (h a) ih

theorem finite_slice [Finite A] (w : A → ℕ) (h : ∀ a, 0 < w a) (n : ℕ) :
    {s | weight w s ≤ n}.Finite :=
  (List.finite_length_le A n).subset fun s hs => (length_bound w h s).trans hs

end LabuteMildnessAndTameGaloisSystems

end
