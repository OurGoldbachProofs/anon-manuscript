import SerreConjectureIITrialityAndExceptional.SctSignCode

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreConjectureIITrialityAndExceptional.Two

variable {K : Type} [Field K]

abbrev M (K : Type) := Matrix Letter Letter K

def diag (K : Type) [Field K] (v : Binary) : M K := Matrix.diagonal fun i => (sign v i : K)

theorem multiplyDiag (v w : Binary) : diag K (v+w) = diag K v * diag K w := by
  simp [diag,Matrix.diagonal_mul_diagonal,multiply]

theorem special (v : Binary) : (diag K v).det = 1 ∧ (diag K v).transpose * diag K v = 1 := by
  constructor
  · rw [diag,Matrix.det_diagonal,← Int.cast_prod,detOne,Int.cast_one]
  · have e : ∀ w : Binary, w+w = 0 := by decide
    rw [show (diag K v).transpose = diag K v from Matrix.diagonal_transpose _,← multiplyDiag,e]
    change Matrix.diagonal _ = _
    rw [← Matrix.diagonal_one]
    congr 1
    funext i
    rw [show sign 0 i = 1 from (show ∀ j, sign 0 j = 1 by decide) i,Int.cast_one]

theorem separates [NeZero (2 : K)] (v w : Binary) (i j : Letter)
    (e : (sign v i : K) = (sign w j : K)) : sign v i = sign w j := by
  have h : (1 : K) ≠ -1 := by
    intro f
    apply NeZero.ne (2 : K)
    linear_combination f
  rcases alternatives v i with a|a <;> rcases alternatives w j with b|b <;>
    simp_all

theorem cardinal [NeZero (2 : K)] : (Set.range (diag K)).ncard = 8 := by
  have h : Function.Injective (diag K) := by
    intro v w e
    exact inject v w fun i => separates (K:=K) v w i i
      (by simpa [diag] using congrArg (fun A : M K => A i i) e)
  rw [Set.ncard_range_of_injective h]
  simp [Binary]

theorem skewFixed [NeZero (2 : K)] (A : M K) (ha : A.transpose = -A)
    (h : ∀ v, diag K v * A = A * diag K v) : A = 0 := by
  ext i j
  by_cases g : i = j
  · subst j
    have e : A i i = -A i i := congrArg (fun B : M K => B i i) ha
    apply mul_left_cancel₀ (NeZero.ne (2 : K))
    simp only [Matrix.zero_apply,mul_zero]
    linear_combination e
  obtain ⟨v,hv⟩ := separate i j g
  have ne : (sign v i : K) - sign v j ≠ 0 :=
    sub_ne_zero.mpr (fun e => hv (separates v v i j e))
  have f := congrArg (fun B : M K => B i j) (h v)
  simp [diag,Matrix.diagonal_mul,Matrix.mul_diagonal] at f
  apply mul_left_cancel₀ ne
  simp only [Matrix.zero_apply,mul_zero]
  linear_combination f

end SerreConjectureIITrialityAndExceptional.Two
