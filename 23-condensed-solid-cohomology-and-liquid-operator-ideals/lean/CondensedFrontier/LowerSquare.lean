import CondensedFrontier.LowerHeads

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedFrontier.Lower
open CondensedAnalytic.LiquidTheory.Price

open Finset Matrix

theorem first_four {x y : I → Vec} (h : frame x y) :
    target ≤ ∑ i, root (bill (info (x i) (y i) (trace_four h i))) := by
  let c := ((∑ i, row (x i) (y i))-4)/2
  let d := ((∑ i, row (y i) (x i))-4)/2
  let f := ((∑ i, tip (x i) (y i))-1)/2
  have hr : (∑ i, row (x i) (y i)) = 4+2*c := by unfold c; ring
  have hs : (∑ i, row (y i) (x i)) = 4+2*d := by unfold d; ring
  have hp : (∑ i, tip (x i) (y i)) = 1+2*f := by unfold f; ring
  have hq : (∑ i, tip (y i) (x i)) = 1+2*f := by
    refine Eq.trans (sum_congr rfl fun _ _ => mul_comm ..) hp
  have ht := frame_swap h
  obtain ⟨hf,hc⟩ := excess h hr hp
  have hd := (excess ht hs hq).2
  apply four_charges (fun i => info (x i) (y i) (trace_four h i)) hf hc hd _ hr hs hp
  intro i
  refine ⟨cap h hp i,mul_le_mul_of_nonneg_left (length_coord _ 0) (abs_nonneg _),
    (mul_comm ..).le.trans (mul_le_mul_of_nonneg_left (length_coord _ 0) (abs_nonneg _)),
    row_cap h hr i,row_cap ht hs i,bounded_axis h hr (hf.trans hc) i,
    ?_⟩
  have ha := bounded_axis ht hs (hf.trans hd) i
  rw [mul_comm (lengthV (y i))] at ha
  exact ha

def weight (i : I) := if i = 0 then 1+g else 1

lemma weight_ge (i : I) : 1 ≤ weight i := by unfold weight; split <;> norm_num [g]

lemma weight_pos (i : I) : 0 < weight i := zero_lt_one.trans_le (weight_ge i)

def C : Mat := Matrix.of fun i j => weight i * H i j * weight j

def J : Mat := Matrix.of fun i j => H i j / (4 * weight i * weight j)

lemma inv_bound (i j : I) : |J i j| ≤ 1/4 := by
  have hu := weight_pos i
  have hv := weight_pos j
  simp only [J,of_apply,abs_div,absH,abs_of_pos (show 0 < 4*weight i*weight j by positivity)]
  apply one_div_le_one_div_of_le (by norm_num)
  nlinarith only [weight_ge i,weight_ge j,
    mul_nonneg (sub_nonneg.mpr (weight_ge i)) (sub_nonneg.mpr (weight_ge j))]

lemma CJ : C*J = 1 := by
  ext i j
  have hi := congrArg (fun M : Mat => M i j) inverseH
  change (H * ((4:ℝ)⁻¹ • H)) i j = (1 : Mat) i j at hi
  rw [Matrix.mul_apply,Matrix.one_apply] at hi ⊢
  calc
    _ = weight i / weight j * (∑ k, H i k * ((4:ℝ)⁻¹ • H) k j) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [C,J,of_apply,Matrix.smul_apply,smul_eq_mul]
      have hj := weight_pos j
      have hk := weight_pos k
      field_simp
    _ = _ := by
      rw [hi]
      split
      · rename_i h
        subst j
        rw [div_self (weight_pos _).ne',mul_one]
      · rw [mul_zero]

lemma mass_C : mass C = total := by
  have ht (i j : I) : |C i j| = weight i*weight j := by
    change |weight i*H i j*weight j| = _
    rw [abs_mul,abs_mul,absH,abs_of_pos (weight_pos i),abs_of_pos (weight_pos j),mul_one]
  simp only [mass,ht,Fin.sum_univ_four]
  norm_num [weight,total,g]

def scale (x : Vec) : Vec := fun i => x i * weight i

lemma length_scale (x : Vec) : lengthV (scale x) = lengthV x + g * |x 0| := by
  have h (i : I) : |scale x i| = |x i| * weight i := by
    rw [scale,abs_mul,abs_of_pos (weight_pos i)]
  simp only [lengthV,h,Fin.sum_univ_four]
  norm_num [weight]
  ring

lemma weighted_bill {x y : Vec} (h : dots x y = 4) :
    bill (info x y h) = mass (vecMulVec (scale x) (scale y)) := by
  rw [mass_rank,length_scale,length_scale]
  simp only [bill,charge,info,row,tip]
  ring

theorem square_bound (u v : I → Vec) (h : (∑ i, vecMulVec (u i) (v i)) = C) :
    target ≤ ∑ i, root (mass (vecMulVec (u i) (v i))) := by
  let x (k i : I) := u k i / weight i
  let y (k i : I) := v k i / weight i
  have hx : frame x y := by
    intro i j
    have hk := congrArg (fun M : Mat => M i j) h
    change (∑ k, vecMulVec (u k) (v k)) i j = C i j at hk
    rw [Matrix.sum_apply] at hk
    simp only [vecMulVec_apply,C,of_apply] at hk
    simp only [x,y,div_mul_div_comm,← Finset.sum_div,hk]
    have hi := weight_pos i
    have hj := weight_pos j
    field_simp
  have ha (i : I) : scale (x i) = u i := by
    funext j
    exact div_mul_cancel₀ _ (weight_pos j).ne'
  have hb (i : I) : scale (y i) = v i := by
    funext j
    exact div_mul_cancel₀ _ (weight_pos j).ne'
  simpa only [weighted_bill,ha,hb] using first_four hx

end CondensedFrontier.Lower
