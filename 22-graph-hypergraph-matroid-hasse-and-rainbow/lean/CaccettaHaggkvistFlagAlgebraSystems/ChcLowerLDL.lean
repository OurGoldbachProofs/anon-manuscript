import CaccettaHaggkvistFlagAlgebraSystems.ChcLowerModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Lower

/-! Integer Gram factorizations for the three-root extension tests.
The six functions of three marks each need only the sum over the three
possible arc directions at any one position. -/

def chooseInt (m : Mark) (x y z : ℤ) : ℤ :=
  match m with
  | .blank => x
  | .arrow => y
  | .back => z

def factors : List (ℕ × Vector) → Block
  | [] => fun _ _ _ _ _ _ => 0
  | (m,u) :: tail => fun a b c d e f =>
      (m : ℤ) * u a b c * u d e f + factors tail a b c d e f

theorem quadratic_add (K L : Block) (v : Vector) :
    quadratic (fun a b c d e f => K a b c d e f + L a b c d e f) v =
      quadratic K v + quadratic L v := by
  simp only [quadratic, add_mul, Four.sum3_add]

theorem quadratic_scale (K : Block) (v : Vector) (m : ℤ) :
    quadratic (fun a b c d e f => m * K a b c d e f) v = m * quadratic K v := by
  simp only [quadratic, mul_assoc, Four.mul_sum3]

theorem quadratic_outer (u v : Vector) :
    quadratic (fun a b c d e f => u a b c * u d e f) v =
      (Four.sum3 fun a => Four.sum3 fun b => Four.sum3 fun c => u a b c * v a b c) ^ 2 := by
  have h (a b c d e f : Mark) :
      u a b c * u d e f * v a b c * v d e f =
        u a b c * v a b c * (u d e f * v d e f) := by ring
  unfold quadratic
  simp only [h]
  rw [sq, ← Four.sum3_mul]
  apply congrArg Four.sum3
  funext a
  rw [← Four.sum3_mul]
  apply congrArg Four.sum3
  funext b
  rw [← Four.sum3_mul]
  simp only [← Four.mul_sum3]

theorem factor_nonneg (t : List (ℕ × Vector)) (v : Vector) :
    0 ≤ quadratic (factors t) v := by
  induction t with
  | nil => simp [factors,quadratic,Four.sum3]
  | cons head tail ih =>
    obtain ⟨m,u⟩ := head
    have he : factors ((m,u) :: tail) =
        fun a b c d e f => (m : ℤ) * (u a b c * u d e f) + factors tail a b c d e f := by
      funext a b c d e f
      simp only [factors, mul_assoc]
    rw [he,quadratic_add,quadratic_scale,quadratic_outer]
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (sq_nonneg _)) ih

theorem psd_of_ldl {w : Dist} {a b e : Mark} (m : ℤ) (hm : 0 < m) (t : List (ℕ × Vector))
    (hf : ∀ c f h d g i, m * block w a b e c f h d g i = factors t c f h d g i) :
    PSD w a b e := by
  intro v
  have he : (fun c f h d g i => m * block w a b e c f h d g i) = factors t := by
    funext c f h d g i
    exact hf c f h d g i
  have hp := factor_nonneg t v
  rw [← he, quadratic_scale] at hp
  exact nonneg_of_mul_nonneg_right hp hm

end Chc.Lower
