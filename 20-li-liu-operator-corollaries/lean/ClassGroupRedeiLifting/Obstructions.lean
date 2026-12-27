import ClassGroupRedeiLifting.Pell
import ClassGroupRedeiLifting.Borders

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ClassGroupRedeiLifting

namespace Lengths
/-- Lengths over the local cyclotomic ring. -/
def second : List ℕ → ℕ
  | [] => 0
  | n::ns => (if 2 ≤ n then 1 else 0) + second ns

def ordinary (e : ℕ) : List ℕ → ℕ
  | [] => 0
  | n::ns => min e (n-e) + ordinary e ns

theorem upper (e : ℕ) (he : 1 ≤ e) (ns : List ℕ) :
    ordinary e ns ≤ e * second ns := by
  induction ns with
  | nil => simp [ordinary,second]
  | cons n ns ih =>
    rw [ordinary,second,mul_add]
    split <;> simp only [mul_one,mul_zero] <;> omega

theorem collapse (p : ℕ) (hp : 3 ≤ p) (ns : List ℕ) (h : second ns = 0) :
    ordinary (p-1) ns = 0 := by
  have b := upper (p-1) (by omega) ns
  rw [h,mul_zero] at b
  omega

theorem indistinguishable (p : ℕ) (hp : 3 ≤ p) :
    second [2] = second [p] ∧ ordinary (p-1) [2] = 0 ∧ ordinary (p-1) [p] = 1 := by
  simp [ordinary,second,show 2 ≤ p by omega]
  omega

theorem field_examples :
    (second [2],ordinary 2 [2]) = (1,0) ∧
    (second [3],ordinary 2 [3]) = (1,1) ∧
    (second [2],ordinary 4 [2]) = (1,0) := by decide

end Lengths

namespace Walls
open Matrix
abbrev F := ZMod 2

def edge : Matrix (Fin 2) (Fin 2) F := vecMulVec 1 1

theorem odd_symmetric : edge.IsSymm ∧ (∀ i, ∑ j, edge i j = 0) ∧ edge.rank = 1 := by
  refine ⟨by apply Matrix.ext;intro i j;simp [edge,vecMulVec_apply],
    by intro i;simp [edge,vecMulVec_apply]; decide,?_⟩
  have l := edge.rank_submatrix_le (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 0)
  rw [rank_of_det_ne_zero (by simp [edge]),Fintype.card_fin] at l
  exact le_antisymm (rank_vecMulVec_le _ _) l

theorem two_shared (a b : F) (ok : (diagonal ![a,b]).det ≠ 0)
    (excess : ℕ) (localLower : (if a = 1 then 2 else 0) + (if b = 1 then 2 else 0) ≤ excess+2) :
    2 ≤ excess := by
  have h : a = 1 ∧ b = 1 :=
    (show ∀ x y : F, x*y ≠ 0 → x = 1 ∧ y = 1 by decide) a b
      (by simpa [det_diagonal,Fin.prod_univ_two] using ok)
  simp [h] at localLower
  omega

theorem no_graph_only_rule :
    ¬ ∃ f : ℕ → ℕ → Prop, (f 1 0 ↔ ∃ x y : ℤ, x^2-34*y^2 = -1) ∧
      (f 1 0 ↔ ∃ x y : ℤ, x^2-82*y^2 = -1) := by
  rintro ⟨f,a,b⟩
  exact Pell.insoluble_small (a.mp (b.mpr Pell.positive_examples.1))

theorem no_deep_rule :
    ¬ ∃ f : ℕ → ℕ → Prop, (f 1 1 ↔ ∃ x y : ℤ, x^2-514*y^2 = -1) ∧
      (f 1 1 ↔ ∃ x y : ℤ, x^2-226*y^2 = -1) := by
  rintro ⟨f,a,b⟩
  exact Pell.insoluble_deep (a.mp (b.mpr Pell.positive_examples.2))

theorem two_points_not_three (z : ZMod 3) :
    z*(1-z) ≠ 0 ↔ z = 2 := by revert z; decide

end Walls

end ClassGroupRedeiLifting
