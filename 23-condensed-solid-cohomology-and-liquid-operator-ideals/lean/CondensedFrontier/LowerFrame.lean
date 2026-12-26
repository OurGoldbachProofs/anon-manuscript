import CondensedFrontier.LowerPair

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedFrontier.Lower
open CondensedAnalytic.LiquidTheory.Price

open Finset Matrix
abbrev I := Fin 4
abbrev Vec := I → ℝ
abbrev Mat := Matrix I I ℝ

def H : Mat := Matrix.of fun i j => if i = 0 ∨ j = 0 ∨ i = j then 1 else -1

lemma absH (i j : I) : |H i j| = 1 := by
  simp only [H,of_apply]
  split <;> norm_num

lemma symmH (i j : I) : H i j = H j i := by
  simp only [H,of_apply]
  split_ifs <;> grind

lemma zeroH (i : I) : H 0 i = 1 := by simp [H]

lemma orthH {i : I} (h : i ≠ 0) : ∑ j, H i j = 0 := by
  fin_cases i <;> first | contradiction | norm_num [Fin.sum_univ_four,H]

lemma inverseH : H * ((4:ℝ)⁻¹ • H) = 1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_four,H,Matrix.smul_apply]

def lengthV (x : Vec) := ∑ i, |x i|

def mass (M : Mat) := ∑ i, ∑ j, |M i j|

lemma length_nn (x : Vec) : 0 ≤ lengthV x := sum_nonneg fun _ _ => abs_nonneg _
lemma length_coord (x : Vec) (i : I) : |x i| ≤ lengthV x :=
  single_le_sum (f := fun j => |x j|) (fun _ _ => abs_nonneg _) (mem_univ i)
lemma mass_nn (M : Mat) : 0 ≤ mass M :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

lemma mass_rank (x y : Vec) : mass (vecMulVec x y) = lengthV x*lengthV y := by
  unfold mass lengthV
  rw [Finset.sum_mul]
  simp only [vecMulVec_apply,abs_mul,Finset.mul_sum]

def frame (x y : I → Vec) := ∀ i j, ∑ k, x k i * y k j = H i j

lemma frame_swap {x y : I → Vec} (h : frame x y) : frame y x := by
  intro i j
  simp_rw [mul_comm (y _ i)]
  exact (h j i).trans (symmH ..)

def dots (x y : Vec) := ∑ i, ∑ j, H i j * (x i * y j)

lemma trace_four {x y : I → Vec} (h : frame x y) (k : I) :
    dots (x k) (y k) = 4 := by
  let X : Mat := Matrix.of (fun i j => x j i)
  let Y : Mat := Matrix.of y
  have hxy : X*Y = H := by ext i j; exact h i j
  have ho : Y * ((4:ℝ)⁻¹ • H) * X = 1 := by
    rw [← mul_eq_one_comm,← Matrix.mul_assoc,hxy]
    exact inverseH
  have hi := congrArg (fun M : Mat => M k k) ho
  change (Y*((4:ℝ)⁻¹ • H)*X) k k = (1 : Mat) k k at hi
  rw [Matrix.mul_apply,Matrix.one_apply] at hi
  simp only [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,ite_true,X,Y,of_apply,
    Finset.sum_mul] at hi
  have ha : (∑ j, ∑ i, y k i * ((4:ℝ)⁻¹ * H i j) * x k j) = dots (x k) (y k) / 4 := by
    unfold dots
    rw [Finset.sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [symmH j i]
    ring
  linarith only [ha,hi]

lemma trace_bound {x y : Vec} (h : dots x y = 4) : 4 ≤ lengthV x * lengthV y := by
  rw [← h,← mass_rank]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => (le_abs_self _).trans_eq ?_
  rw [abs_mul,absH,one_mul,vecMulVec_apply]

def row (x y : Vec) := |x 0| * lengthV y
def tip (x y : Vec) := |x 0| * |y 0|

lemma row_nn (x y : Vec) : 0 ≤ row x y := mul_nonneg (abs_nonneg _) (length_nn _)

def info (x y : Vec) (h : dots x y = 4) : Data where
  e := (lengthV x*lengthV y-4)/2
  r := row x y
  s := row y x
  p := tip x y
  he := by linarith only [trace_bound h]
  hr := row_nn _ _
  hs := row_nn _ _
  hp := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  rel := by unfold row tip; ring

end CondensedFrontier.Lower
