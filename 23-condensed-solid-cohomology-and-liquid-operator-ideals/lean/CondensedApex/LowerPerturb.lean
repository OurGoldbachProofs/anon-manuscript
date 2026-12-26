import CondensedApex.LowerFrame
import CondensedApex.LowerEnvelope

/-! The old inverse repairs the new decomposition after conjugation. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedApex.Lower
open CondensedFrontier.Lower
open CondensedAnalytic.LiquidTheory.Price hiding weight mass
open Finset
open Matrix hiding J

def back (x : Vec) : Vec := fun i => shrink i*x i
def down (E : Mat) : Mat := Matrix.of fun i j => shrink i*E i j*shrink j

lemma down_le (E : Mat) : mass (down E) ≤ mass E := by
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [down,of_apply,abs_mul,abs_mul,abs_of_pos (shrink_pos i),abs_of_pos (shrink_pos j)]
  exact (mul_le_of_le_one_right (mul_nonneg (shrink_pos i).le (abs_nonneg _)) (shrink_le j)).trans
    (mul_le_of_le_one_left (abs_nonneg _) (shrink_le i))

lemma descend {u v : I → Vec} {E : Mat} (h : (∑ i, vecMulVec (u i) (v i)) = M-E) :
    (∑ i, vecMulVec (back (u i)) (back (v i))) = C-down E := by
  ext i j
  have hi := Wpos i
  have hj := Wpos j
  have ha := congrArg (fun A : Mat => A i j) h
  simp only [Matrix.sum_apply,vecMulVec_apply,Matrix.sub_apply,M,of_apply] at ha
  rw [Matrix.sum_apply]
  calc
    _ = shrink i*(∑ k, u k i*v k j)*shrink j := by
      rw [Finset.mul_sum,Finset.sum_mul]
      refine sum_congr rfl fun _ _ => ?_
      rw [vecMulVec_apply,back,back]
      ring
    _ = _ := by
      rw [ha,Matrix.sub_apply,down,of_apply,C,of_apply,shrink,shrink]
      field_simp

lemma estimate {x z : Vec} {E : Mat} (h : (1-down E*J) *ᵥ back z = back x) :
    (1-mass E/4)*lengthV z ≤ lengthV x := by
  let r := J *ᵥ back z
  have hr (j : I) : |r j| ≤ lengthV z/4 := by
    change |∑ l, J j l * back z l| ≤ (∑ l, |z l|)/4
    rw [Finset.sum_div]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
    rw [abs_mul,back,abs_mul,abs_of_pos (shrink_pos l)]
    linarith only [mul_le_mul (inv_bound j l)
      (mul_le_of_le_one_left (abs_nonneg (z l)) (shrink_le l))
        (mul_nonneg (shrink_pos _).le (abs_nonneg _)) (by norm_num)]
  have hb (i : I) : z i - x i = ∑ j, E i j*(shrink j*r j) := by
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,← Matrix.mulVec_mulVec] at h
    have hj := congrFun (show back z-back x = down E *ᵥ J *ᵥ back z by rw [← h, sub_sub_cancel]) i
    change shrink i*z i-shrink i*x i = ∑ j, down E i j*r j at hj
    apply mul_left_cancel₀ (shrink_pos i).ne'
    rw [mul_sub,hj,Finset.mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    rw [down,of_apply]
    ring
  suffices lengthV z - lengthV x ≤ mass E*(lengthV z/4) by linarith
  unfold mass
  rw [Finset.sum_mul]
  change (∑ i, |z i|) - (∑ i, |x i|) ≤ _
  rw [← Finset.sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  refine (abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [hb,Finset.sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul,abs_mul,abs_of_pos (shrink_pos _)]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (abs_nonneg _) (shrink_le _)).trans (hr j)) (abs_nonneg _)

theorem repaired {x y : I → Vec} {E : Mat} (h : (∑ i, vecMulVec (x i) (y i)) = M-E)
    (he : mass E < 4) :
    root (1-mass E/4)*cutoff ≤ ∑ i, root (mass (vecMulVec (x i) (y i))) := by
  obtain ⟨L,hL,hR⟩ := repair ((down_le E).trans_lt he)
  let z (k i : I) := (L *ᵥ back (x k)) i / shrink i
  have hz (k : I) : back (z k) = L *ᵥ back (x k) := by
    funext i
    exact mul_div_cancel₀ _ (shrink_pos _).ne'
  have old : (∑ k, vecMulVec (back (z k)) (back (y k))) = C := by
    simp_rw [hz,← Matrix.mul_vecMulVec,← Matrix.mul_sum,descend h,hL]
  have new : (∑ k, vecMulVec (z k) (y k)) = M := by
    ext i j
    apply mul_left_cancel₀ (shrink_pos i).ne'
    apply mul_right_cancel₀ (shrink_pos j).ne'
    rw [Matrix.sum_apply,Finset.mul_sum,Finset.sum_mul]
    calc
      _ = (∑ k, vecMulVec (back (z k)) (back (y k))) i j := by
        rw [Matrix.sum_apply]
        refine sum_congr rfl fun _ _ => ?_
        simp only [vecMulVec_apply,back]
        ring
      _ = _ := by
        have hi := Wpos i
        have hj := Wpos j
        rw [old,M,of_apply,C,of_apply,shrink,shrink]
        field_simp
  have hn : 0 ≤ 1-mass E/4 := by linarith
  refine (mul_le_mul_of_nonneg_left (square _ _ new) (root_nn hn)).trans ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [← root_mul hn (mass_nn _)]
  refine root_mono (mul_nonneg hn (mass_nn _)) ?_
  rw [mass_rank,mass_rank,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (length_nn _)
  apply estimate
  rw [hz,Matrix.mulVec_mulVec,hR,Matrix.one_mulVec]

end CondensedApex.Lower
