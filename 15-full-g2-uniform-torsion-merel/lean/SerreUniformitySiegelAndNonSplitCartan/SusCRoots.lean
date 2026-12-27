import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Cartan

open Matrix
variable {k : Type*} [Field k]

def root (i j : Fin 2) (h : i ≠ j) (t : k) : GL (Fin 2) k :=
  SpecialLinearGroup.toGL (SpecialLinearGroup.transvection h t)

theorem upper_entries (x : k) :
    (root 0 1 zero_ne_one x).val = !![1,x;0,1] := by
  change (1 : Matrix (Fin 2) (Fin 2) k) + Matrix.single 0 1 x = _
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem lower_entries (x : k) :
    (root 1 0 one_ne_zero x).val = !![1,0;x,1] := by
  change (1 : Matrix (Fin 2) (Fin 2) k) + Matrix.single 1 0 x = _
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem root_span {p : ℕ} [Fact p.Prime] {H : Subgroup (GL (Fin 2) (ZMod p))}
    {i j : Fin 2} {h : i ≠ j} {a : ZMod p} (ha : a ≠ 0) (hm : root i j h a ∈ H)
    (t : ZMod p) : root i j h t ∈ H := by
  have hn : ∀ n : ℕ, root i j h ((n : ZMod p) * a) ∈ H := by
    intro n
    induction n with
    | zero => simp [root, SpecialLinearGroup.transvection_coeff_zero]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, root, SpecialLinearGroup.transvection_add, map_mul]
      exact H.mul_mem ih hm
  simpa [ha] using hn (t / a).val

end SerreUniformitySiegelAndNonSplitCartan.Cartan
