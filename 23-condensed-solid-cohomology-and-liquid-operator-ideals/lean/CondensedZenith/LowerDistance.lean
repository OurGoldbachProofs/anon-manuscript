import CondensedApex.LowerWitness

/-! Distances from the weighted sign matrix to the first two relevant rank strata. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
noncomputable section
namespace CondensedZenith.Anisotropic
open CondensedFrontier.Lower
open Finset Matrix

def rad : Vec := ![148189/87691,76428/87691,1,1]
def wt (i : I) := rad i ^ 2
def Z : Mat := Matrix.of fun i j => wt i * H i j * wt j
def invZ : Mat := Matrix.of fun i j => H i j / (4 * wt i * wt j)

lemma radPos (i : I) : 0 < rad i := by fin_cases i <;> norm_num [rad]
lemma wtPos (i : I) : 0 < wt i := pow_pos (radPos i) _

lemma totalZ : 63/2 ≤ mass Z := by
  norm_num [mass,Fin.sum_univ_four,Z,H,wt,rad]

lemma inverse : Z * invZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_four,Z,invZ,wt,rad,H]

lemma invSmall (i j : I) : |invZ i j| ≤ 10/23 := by
  rw [invZ,of_apply,abs_div,absH,abs_of_pos (show 0 < 4*wt i*wt j by
    have := wtPos i; have := wtPos j; positivity)]
  fin_cases i <;> fin_cases j <;> norm_num [wt,rad]

lemma minorCore (x y a b : ℝ) (hx : |y| ≤ |x|) (hp : 0 < |x|) :
    2 ≤ |1-x*a| + |1-x*b| + |1-y*a| + |-1-y*b| := by
  apply le_of_mul_le_mul_left _ hp
  have e : 2*x = x*((1-y*a)-(-1-y*b)) - y*((1-x*a)-(1-x*b)) := by ring
  have h := congrArg abs e
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  rw [mul_comm |x|,h]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  linarith only [
    mul_le_mul_of_nonneg_left (abs_sub (1-y*a) (-1-y*b)) hp.le,
    mul_le_mul hx (abs_sub (1-x*a) (1-x*b)) (abs_nonneg _) hp.le]

lemma minorTwo (x y a b : ℝ) :
    2 ≤ |1-x*a| + |1-x*b| + |1-y*a| + |-1-y*b| := by
  rcases le_total |y| |x| with h|h
  · rcases eq_or_lt_of_le (abs_nonneg x) with e|e
    · rw [← e] at h
      rw [abs_eq_zero.mp e.symm,abs_nonpos_iff.mp h]
      norm_num
    exact minorCore x y a b h e
  rcases eq_or_lt_of_le (abs_nonneg y) with e|e
  · rw [← e] at h
    rw [abs_eq_zero.mp e.symm,abs_nonpos_iff.mp h]
    norm_num
  have a₁ := minorCore y x a (-b) h e
  rw [mul_neg,mul_neg,show 1 - -(y*b) = -(-1-y*b) by ring,abs_neg,
    show -1 - -(x*b) = -(1-x*b) by ring,abs_neg] at a₁
  linarith only [a₁]

lemma priceError (x y : Vec) (i j : I) :
    |(Z - vecMulVec x y) i j| = wt i * wt j *
      |H i j - (x i / wt i)*(y j / wt j)| := by
  rw [Matrix.sub_apply,Z,of_apply,vecMulVec_apply,
    ← abs_of_pos (mul_pos (wtPos i) (wtPos j)),← abs_mul]
  congr 1
  have := wtPos i
  have := wtPos j
  field_simp

/-- Sum the six incompatible minors with their opposite-corner weights. -/
theorem oneDistance (x y : Vec) : 10 ≤ mass (Z - vecMulVec x y) := by
  let e (i j : I) := |H i j - (x i / wt i)*(y j / wt j)|
  have h (i j : I) (hi : i ≠ 0) (hj : j ≠ 0) (hd : i ≠ j) :
      2 ≤ e 0 0 + e 0 j + e i 0 + e i j := by
    simp only [e,H,of_apply,hi,hj,hd,true_or,or_true,ite_true,false_or,ite_false]
    exact minorTwo _ _ _ _
  have q : mass (Z - vecMulVec x y) = ∑ i, ∑ j, wt i * wt j * e i j :=
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => priceError _ _ _ _
  rw [q]
  norm_num [Fin.sum_univ_four,wt,rad]
  have hp (i j : I) : 0 ≤ e i j := abs_nonneg _
  linarith only [h 1 2 (by decide) (by decide) (by decide),h 1 3 (by decide) (by decide) (by decide),
    h 2 1 (by decide) (by decide) (by decide),h 2 3 (by decide) (by decide) (by decide),
    h 3 1 (by decide) (by decide) (by decide),h 3 2 (by decide) (by decide) (by decide),
    hp 0 0,hp 0 1,hp 0 2,hp 0 3,hp 1 0,hp 1 1,hp 1 2,hp 1 3,
    hp 2 0,hp 2 1,hp 2 2,hp 2 3,hp 3 0,hp 3 1,hp 3 2,hp 3 3]

end CondensedZenith.Anisotropic
