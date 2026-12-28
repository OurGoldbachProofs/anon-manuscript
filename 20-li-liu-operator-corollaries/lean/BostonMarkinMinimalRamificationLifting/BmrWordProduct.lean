import Mathlib.RingTheory.Congruence.Hom
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

-- Formal noncommutative series, with no finiteness assumption on the alphabet.
def Words (R ι : Type) := List ι → R

variable {R ι : Type}

def fox (i : ι) (a : Words R ι) : Words R ι := fun w => a (i :: w)

variable [CommRing R]

instance wordsAdd : AddCommGroup (Words R ι) :=
  inferInstanceAs (AddCommGroup (List ι → R))

def delta : Words R ι
  | [] => 1
  | _ :: _ => 0

def convolution (a b : Words R ι) : Words R ι := fun w =>
  List.rec (motive := fun _ => Words R ι → R) (fun f => f [] * b [])
    (fun i v rec f => f [] * b (i :: v) + rec (fox i f)) w a

theorem convolution_cons (a b : Words R ι) (i : ι) (w : List ι) :
    convolution a b (i::w) = a [] * b (i::w) + convolution (fox i a) b w := rfl

theorem conv_add_left (a b f : Words R ι) :
    convolution (a + b) f = convolution a f + convolution b f := by
  funext w
  induction w generalizing a b with
  | nil => exact add_mul _ _ _
  | cons i w ih =>
    have e := ih (fox i a) (fox i b)
    change convolution (fox i a + fox i b) f w =
      convolution (fox i a) f w + convolution (fox i b) f w at e
    change (a [] + b []) * f (i::w) + convolution (fox i a + fox i b) f w =
      (a [] * f (i::w) + convolution (fox i a) f w) +
      (b [] * f (i::w) + convolution (fox i b) f w)
    rw [e]
    ring

theorem conv_add_right (f a b : Words R ι) :
    convolution f (a + b) = convolution f a + convolution f b := by
  funext w
  induction w generalizing f with
  | nil => exact mul_add _ _ _
  | cons i w ih =>
    change f [] * (a (i::w) + b (i::w)) + convolution (fox i f) (a+b) w =
      (f [] * a (i::w) + convolution (fox i f) a w) +
      (f [] * b (i::w) + convolution (fox i f) b w)
    have e : convolution (fox i f) (a+b) w = convolution (fox i f) a w + convolution (fox i f) b w := ih _
    rw [e]
    ring

end BostonMarkinMinimalRamificationLifting

end
