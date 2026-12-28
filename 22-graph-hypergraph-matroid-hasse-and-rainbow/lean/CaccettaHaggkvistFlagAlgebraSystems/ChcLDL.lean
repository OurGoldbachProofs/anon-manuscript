import CaccettaHaggkvistFlagAlgebraSystems.ChcProfile

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

namespace Four

def factors : List (ℕ × Vector) → Block
  | [] => fun _ _ _ _ => 0
  | (q,u) :: tail => fun b d c e =>
    (q : ℤ) * u b d * u c e + factors tail b d c e

theorem sum3_add (f g : Mark → ℤ) :
    (sum3 fun x => f x + g x) = sum3 f + sum3 g := by unfold sum3; ring

theorem sum3_mul (f : Mark → ℤ) (c : ℤ) :
    (sum3 fun x => f x * c) = sum3 f * c := by unfold sum3; ring

theorem mul_sum3 (f : Mark → ℤ) (c : ℤ) :
    (sum3 fun x => c * f x) = c * sum3 f := by unfold sum3; ring

theorem quadratic_add (K L : Block) (v : Vector) :
    quadratic (fun a b c d => K a b c d + L a b c d) v =
      quadratic K v + quadratic L v := by
  simp only [quadratic, add_mul, sum3_add]

theorem quadratic_scale (K : Block) (v : Vector) (m : ℤ) :
    quadratic (fun a b c d => m * K a b c d) v = m * quadratic K v := by
  simp only [quadratic, mul_assoc, mul_sum3]

theorem quadratic_square (u v : Vector) :
    quadratic (fun a b c d => u a b * u c d) v =
      (sum3 fun a => sum3 fun b => u a b * v a b) ^ 2 := by
  have h (a b c d : Mark) :
      u a b * u c d * v a b * v c d = u a b * v a b * (u c d * v c d) := by ring
  unfold quadratic
  simp only [h]
  rw [sq]
  rw [← sum3_mul]
  apply congrArg sum3
  funext a
  rw [← sum3_mul]
  simp only [← mul_sum3]

theorem positive_factors (t : List (ℕ × Vector)) (v : Vector) :
    0 ≤ quadratic (factors t) v := by
  induction t with
  | nil => simp [factors,quadratic,sum3]
  | cons head tail ih =>
    obtain ⟨q,u⟩ := head
    have he : factors ((q,u) :: tail) =
        fun a b c d => (q : ℤ) * (u a b * u c d) + factors tail a b c d := by
      funext a b c d
      simp only [factors, mul_assoc]
    rw [he,quadratic_add,quadratic_scale,quadratic_square]
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (sq_nonneg _)) ih

theorem psd_of_decomposition (K : Block) (m : ℤ) (hm : 0 < m)
    (t : List (ℕ × Vector))
    (h : ∀ a b c d, m * K a b c d = factors t a b c d) (v : Vector) :
    0 ≤ quadratic K v := by
  have he : (fun a b c d => m * K a b c d) = factors t := by
    funext a b c d
    exact h a b c d
  have hp := positive_factors t v
  rw [← he, quadratic_scale] at hp
  exact nonneg_of_mul_nonneg_right hp hm

end Four

end Chc
