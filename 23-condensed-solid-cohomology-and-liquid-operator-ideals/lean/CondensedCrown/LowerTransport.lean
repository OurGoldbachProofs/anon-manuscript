import CondensedZenith.LowerReplay

noncomputable section
open Finset Matrix CondensedZenith.Anisotropic CondensedFrontier.Lower
open CondensedAnalytic.LiquidTheory.Price hiding mass
namespace CondensedCrown.Tuned

/-- Larger diagonal weights can use the two distances for the original matrix. -/
def reweight (w : Vec) : Mat := of fun i j => w i * H i j * w j
def undo (w : Vec) (x : Vec) : Vec := fun i => wt i / w i * x i
def down (w : Vec) (E : Mat) : Mat := of fun i j => wt i / w i * E i j * (wt j / w j)
def unweight (w x : Vec) : Vec := fun i => x i / w i
def inv (w : Vec) : Mat := of fun i j => H i j / (4*w i*w j)
def sizeAt (w x y : Vec) := (∑ i, w i * |x i|) * (∑ j, w j * |y j|)

variable {w : Vec} (hw : ∀ i, wt i ≤ w i)

lemma down_contract (h : ∀ i, wt i ≤ w i) (E : Mat) : mass (down w E) ≤ mass E := by
  have hg (i : I) : 0 ≤ wt i / w i ∧ wt i / w i ≤ 1 :=
    ⟨div_nonneg (wtPos i).le ((wtPos i).le.trans (h i)),
      (div_le_one ((wtPos i).trans_le (h i))).mpr (h i)⟩
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [down,of_apply,abs_mul,abs_mul,abs_of_nonneg (hg i).1,abs_of_nonneg (hg j).1]
  exact (mul_le_of_le_one_right (mul_nonneg (hg i).1 (abs_nonneg _)) (hg j).2).trans
    (mul_le_of_le_one_left (abs_nonneg _) (hg i).2)

include hw

lemma down_base : down w (reweight w) = Z := by
  ext i j
  have := (wtPos i).trans_le (hw i)
  have := (wtPos j).trans_le (hw j)
  simp only [down,reweight,Z,of_apply]
  field_simp

lemma distance (x y : Vec) : 10 ≤ mass (reweight w - vecMulVec x y) := by
  apply le_trans _ (down_contract hw _)
  have he : down w (reweight w - vecMulVec x y) = Z - vecMulVec (undo w x) (undo w y) := by
    rw [← down_base hw]
    ext i j
    simp only [down,of_apply,Matrix.sub_apply,vecMulVec_apply,undo]
    ring
  rw [he]
  exact oneDistance _ _

lemma inv_eq : reweight w * inv w = 1 := by
  ext i j
  have hv (k : I) := (wtPos k).trans_le (hw k)
  have h : (reweight w * inv w) i j = w i / w j * (H * ((4:ℝ)⁻¹ • H)) i j := by
    rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [reweight,inv,of_apply,Matrix.smul_apply,smul_eq_mul]
    have := hv i
    have := hv j
    have := hv k
    field_simp
  rw [h,inverseH,Matrix.one_apply]
  split
  next e => simp [e,(hv j).ne']
  exact mul_zero _

lemma entry_bound (i j : I) : |inv w i j| ≤ 10/23 := by
  have hv (k : I) := (wtPos k).trans_le (hw k)
  have h := invSmall i j
  rw [invZ,of_apply,abs_div,absH,abs_of_pos (mul_pos (mul_pos (by norm_num) (wtPos i))
    (wtPos j))] at h
  rw [inv,of_apply,abs_div,absH,abs_of_pos (mul_pos (mul_pos (by norm_num) (hv i)) (hv j))]
  apply le_trans _ h
  exact one_div_le_one_div_of_le (mul_pos (mul_pos (by norm_num) (wtPos i)) (wtPos j))
    (mul_le_mul (mul_le_mul_of_nonneg_left (hw i) (by norm_num)) (hw j)
      (wtPos j).le (mul_nonneg (by norm_num) (hv i).le))

lemma rescale {u v : I → Vec} (e : (∑ i, vecMulVec (u i) (v i)) = reweight w) :
    frame (unweight w ∘ u) (unweight w ∘ v) ∧
    ∀ i, sizeAt w (unweight w (u i)) (unweight w (v i)) = mass (vecMulVec (u i) (v i)) := by
  have hv (i : I) := (wtPos i).trans_le (hw i)
  constructor
  · intro i j
    have h := congrArg (fun a : Mat => a i j) e
    simp only [Matrix.sum_apply,vecMulVec_apply,reweight,of_apply] at h
    simp only [unweight,Function.comp_apply,div_mul_div_comm,← sum_div,h]
    have := hv i
    have := hv j
    field_simp
  intro i
  have f (x : Vec) : (∑ j, w j * |unweight w x j|) = lengthV x := by
    refine sum_congr rfl fun j _ => ?_
    rw [unweight,abs_div,abs_of_pos (hv j),mul_div_cancel₀ _ (hv j).ne']
  rw [sizeAt,f,f,mass_rank]

lemma minimum_atom {x y : I → Vec} (h : frame x y) (i : I) :
    23/10 ≤ sizeAt w (x i) (y i) := by
  have hp (a : Vec) : 0 ≤ ∑ j, wt j * |a j| :=
    sum_nonneg fun j _ => mul_nonneg (wtPos _).le (abs_nonneg _)
  have hq (a : Vec) : (∑ j, wt j * |a j|) ≤ ∑ j, w j * |a j| :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hw j) (abs_nonneg _)
  apply (minBill h i).trans
  simp only [CondensedZenith.Anisotropic.bill,mass_rank,lengthV,lift,abs_mul,abs_of_pos (wtPos _)]
  exact mul_le_mul (hq _) (hq _) (hp _) ((hp _).trans (hq _))

end CondensedCrown.Tuned
