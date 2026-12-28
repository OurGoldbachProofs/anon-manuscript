import LabuteMildnessAndTameGaloisSystems.LmtWordDegree

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A B : Type}

def hubWeight (a : ℕ) : A ⊕ B → ℕ := Sum.elim (fun _ => a+1) (fun _ => a)

theorem hub_positive {a : ℕ} (ha : 0 < a) (x : A ⊕ B) : 0 < hubWeight a x := by
  cases x
  · exact Nat.succ_pos _
  · exact ha

theorem weighted_gap {a : ℕ} (ha : 1 < a) (x y : A) (q : B) :
    weight (hubWeight a) [.inl x,.inr q] < weight (hubWeight a) ([.inl x,.inl y] : List (A ⊕ B)) ∧
    weight (hubWeight a) [.inl x,.inr q] < weight (hubWeight a) ([.inr q,.inr q,.inr q] : List (A ⊕ B)) := by
  simp [weight,hubWeight]
  omega

theorem long_tail {a : ℕ} (s : List (A ⊕ B)) : s.length*a ≤ weight (hubWeight a) s := by
  induction s with
  | nil => simp
  | cons x t ih =>
    rw [List.length_cons,Nat.succ_mul,weight_cons,add_comm]
    exact Nat.add_le_add (by cases x; exact Nat.le_succ _; exact le_rfl) ih

end LabuteMildnessAndTameGaloisSystems

end
