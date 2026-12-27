import ClassGroupRedeiLifting.Artin

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ClassGroupRedeiLifting

namespace Certificates
open Matrix Artin

/-- The binary bit of a quartic residue of an odd prime. -/
def fourth (a p : ℕ) : F := if a ^ ((p-1)/4) % p = 1 then 0 else 1

theorem old_symbols :
    5^120 % 241 = 1 ∧ 241^2 % 5 = 1 ∧ fourth 5 241 = 1 ∧ fourth 241 5 = 0 := by
  decide +kernel

theorem old_symbols_equal :
    5^14 % 29 = 1 ∧ 29^2 % 5 = 1 ∧ fourth 5 29 = 1 ∧ fourth 29 5 = 1 := by
  decide +kernel

theorem second_layer_loss {n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (i j : Fin n) (z : F)
    (p : A i j = fourth 5 241 + z) (q : A j i = fourth 241 5 + z) :
    1 ≤ A.rank := by
  rw [old_symbols.2.2.1] at p
  rw [old_symbols.2.2.2] at q
  have e : A i j ≠ A j i := by rw [p,q]; exact fun h => one_ne_zero (add_right_cancel h)
  have hit (u v : Fin n) (h : A u v ≠ 0) : 1 ≤ A.rank := by
    have g := A.rank_submatrix_le (fun _ : Fin 1 => u) (fun _ : Fin 1 => v)
    rw [rank_of_det_ne_zero (by simpa using h),Fintype.card_fin] at g
    exact g
  by_cases b : A i j = 0
  · exact hit j i (by rwa [b,ne_comm] at e)
  exact hit i j b

/-- Norm equations for the six unordered pairs of a four-prime set. -/
theorem conics :
    (7:ℤ)^2-5*2^2 = 29 ∧ 19^2-5*6^2 = (181:ℤ) ∧
    (-31:ℤ)^2-5*12^2 = 241 ∧ 35^2-29*6^2 = (181:ℤ) ∧
    (345:ℤ)^2-29*64^2 = 241 ∧ (-4415:ℤ)^2-181*328^2 = 241*9^2 := by
  norm_num

/-- A star with two compulsory edges. -/
theorem shared_star (z : Fin 2 → F) (h : z 0 = 0 ∨ z 1 = 0) :
    (diagonal z).det = 0 := by
  rw [det_diagonal,Fin.prod_univ_two]
  exact mul_eq_zero.mpr h

theorem two_leaves_restore :
    (!![1,0,1;0,1,0;1,0,0] : Matrix (Fin 3) (Fin 3) F).det = 1 := by
  rw [det_fin_three]; decide

theorem real_tower_bound (t u : ℕ) (rank : 6 ≤ t) (units : u ≤ 2) :
    4*(t+u) < t*t := by nlinarith

theorem imaginary_tower_bound (t : ℕ) (rank : 5 ≤ t) :
    4*(t+1) < t*t := by nlinarith

end Certificates

end ClassGroupRedeiLifting
