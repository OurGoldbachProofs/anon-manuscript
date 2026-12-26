import Char2Symplectic.HermExchange

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Hermitian
open Matrix
open scoped Classical
variable {K I J : Type} [Field K]

def join (A : Matrix I I K) (B : Matrix J J K) : Matrix (I ⊕ J) (I ⊕ J) K :=
  fromBlocks A 0 0 B

theorem join_star [StarRing K] {A : Matrix I I K} {B : Matrix J J K}
    (ha : A.IsHermitian) (hb : B.IsHermitian) : (join A B).IsHermitian := by
  unfold IsHermitian at *
  rw [join,fromBlocks_conjTranspose,ha,hb,conjTranspose_zero,conjTranspose_zero]

theorem join_feasible [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    (A : Matrix I I K) (B : Matrix J J K) (X : Set (I ⊕ J)) :
    Feasible (join A B) X ↔ Feasible A (Sum.inl ⁻¹' X) ∧ Feasible B (Sum.inr ⁻¹' X) := by
  have h : rows (join A B) X =
      fromBlocks (rows A (Sum.inl ⁻¹' X)) 0 0 (rows B (Sum.inr ⁻¹' X)) := by
    ext i j
    cases i <;> cases j <;> simp [rows, join, Matrix.one_apply]
  rw [feasible_iff,h,det_fromBlocks_zero₂₁,mul_ne_zero_iff,feasible_iff,feasible_iff]

def swapBlock (K : Type) [Field K] (b : Bool) : Matrix (Fin 2) (Fin 2) K :=
  if b then !![0,1;1,0] else 0

theorem swap_test (b : Bool) (X : Set (Fin 2)) :
    Feasible (swapBlock K b) X ↔
      (0 ∉ X ∧ 1 ∉ X) ∨ (b = true ∧ 0 ∈ X ∧ 1 ∈ X) := by
  rw [feasible_iff,det_fin_two]
  cases b <;> by_cases a : 0 ∈ X <;> by_cases d : 1 ∈ X <;>
    norm_num [rows, swapBlock, a, d]

variable [StarRing K]

def tailBlock (w : K) (b f : Bool) : Matrix (Fin 3) (Fin 3) K :=
  if b then !![0,1,1;1,0,w;1,star w,0] else if f then !![1,0,0;0,0,1;0,1,0] else !![1,0,0;0,0,0;0,0,0]

def seven (w : K) (pair triangle extra : Bool) :=
  join (swapBlock K true) (join (swapBlock K pair) (tailBlock w triangle extra))

theorem swap_star (b : Bool) : (swapBlock K b).IsHermitian := by
  ext i j
  cases b <;> fin_cases i <;> fin_cases j <;> simp [swapBlock]

theorem seven_star (w : K) (b c f : Bool) : (seven w b c f).IsHermitian := by
  apply join_star (swap_star _)
  apply join_star (swap_star _)
  ext i j
  cases c <;> cases f <;> fin_cases i <;> fin_cases j <;> simp [tailBlock]

def tailTest (b f : Bool) (X : Set (Fin 3)) : Prop :=
  if b then (0 ∉ X ∧ 1 ∉ X ∧ 2 ∉ X) ∨
    (0 ∈ X ∧ 1 ∈ X) ∨ (0 ∈ X ∧ 2 ∈ X) ∨ (1 ∈ X ∧ 2 ∈ X)
  else if f then (1 ∈ X ↔ 2 ∈ X) else 1 ∉ X ∧ 2 ∉ X

set_option maxHeartbeats 650000 in
theorem tail_test {w : K} (hw : star w + w = 1) (hn : w * star w = 1)
    (b f : Bool) (X : Set (Fin 3)) :
    Feasible (tailBlock w b f) X ↔ tailTest b f X := by
  have hn' : star w * w = 1 := (mul_comm _ _).trans hn
  have hw' : w + star w = 1 := (add_comm _ _).trans hw
  rw [feasible_iff,det_fin_three]
  cases b <;> cases f <;> by_cases a : 0 ∈ X <;> by_cases d : 1 ∈ X <;> by_cases e : 2 ∈ X <;>
    norm_num [tailBlock, tailTest, rows, a, d, e, hn, hn', hw, hw']

/-- The switch at the root, an optional second switch and either
a free bit or the unbalanced triangle on the remaining three ports. -/
theorem seven_test {w : K} (hw : star w + w = 1) (hn : w * star w = 1)
    (b c f : Bool) (X : Set (Fin 2 ⊕ Fin 2 ⊕ Fin 3)) :
    let S := Sum.inl ⁻¹' X
    let T := Sum.inl ⁻¹' (Sum.inr ⁻¹' X)
    let U := Sum.inr ⁻¹' (Sum.inr ⁻¹' X)
    Feasible (seven w b c f) X ↔ (0 ∈ S ↔ 1 ∈ S) ∧
      ((0 ∉ T ∧ 1 ∉ T) ∨ (b = true ∧ 0 ∈ T ∧ 1 ∈ T)) ∧ tailTest c f U := by
  dsimp only
  rw [seven,join_feasible,join_feasible,swap_test,swap_test,tail_test hw hn]
  tauto

end Char2Symplectic.Hermitian
