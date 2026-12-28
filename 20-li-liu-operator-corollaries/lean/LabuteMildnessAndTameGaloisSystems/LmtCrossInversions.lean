import LabuteMildnessAndTameGaloisSystems.LmtCrossWords

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A B : Type}

def leftCount (s : List (A ⊕ B)) : ℕ := (s.filter Sum.isLeft).length

def rightCount (s : List (A ⊕ B)) : ℕ := (s.filter Sum.isRight).length

def inversions : List (A ⊕ B) → ℕ :=
  List.rec (motive := fun _ => ℕ) 0
    (fun z t k => Sum.elim (fun _ => rightCount t + k) (fun _ => k) z)

theorem inversions_left (x : A) (s : List (A ⊕ B)) :
    inversions (.inl x :: s) = rightCount s + inversions s := rfl

theorem inversions_right (x : B) (s : List (A ⊕ B)) :
    inversions (.inr x :: s) = inversions s := rfl

theorem swap_smaller (x : A) (y : B) (a b : List (A ⊕ B)) :
    inversions (a ++ [.inr y,.inl x] ++ b) < inversions (a ++ [.inl x,.inr y] ++ b) := by
  induction a with
  | nil => simp [inversions_left,inversions_right,rightCount,List.filter_cons,Sum.isRight]
  | cons z t ih =>
    cases z with
    | inr z => exact ih
    | inl z =>
      simp only [List.cons_append,inversions_left]
      have e : rightCount (t ++ [.inr y,.inl x] ++ b) =
          rightCount (t ++ [.inl x,.inr y] ++ b) := by simp [rightCount,List.filter_cons,Sum.isRight]
      rw [e]
      exact Nat.add_lt_add_left ih _

end LabuteMildnessAndTameGaloisSystems

end
