import CondensedFrontier.LowerCountable

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedFrontier.Lower
open CondensedAnalytic.LiquidTheory.Price hiding weight

open CondensedAnalytic.LiquidTheory.Rigidity CondensedAnalytic.LiquidTheory.Mixed
open CondensedAnalytic.LiquidTheory.Approx CondensedAnalytic.LiquidTheory.Spectrum
open CondensedAnalytic.LiquidTheory.ProductIdeal CondensedAnalytic.OperatorIdeals.C1
open CondensedDeep
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def indices : Fin 4 ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
def unitOut (i : I) : Target := lp.single 1 (indices i) (weight i)
def matrixOp (φ : I → E →L[ℝ] ℝ) : E →L[ℝ] Target :=
  ∑ i, (φ i).smulRight (unitOut i)
def input (i : I) : Source →L[ℝ] ℝ := coord ∞ (indices i)
def output (j : I) : Target →L[ℝ] ℝ := ∑ i, H i j • coord 1 (indices i)
def radius : ℝ := 35307/20000+3

lemma matrix_value (φ : I → E →L[ℝ] ℝ) (x : E) (i : I) :
    matrixOp φ x (indices i) = φ i x * weight i := by
  simp only [matrixOp,_root_.sum_apply,ContinuousLinearMap.smulRight_apply,lp.coeFn_sum,
    Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,unitOut,smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [lp.single_apply_self]
  · intro j _ h
    rw [lp.single_apply_ne _ _ _ (fun he => h.symm (indices.injective he)),mul_zero]
  simp

lemma output_value (j : I) (x : Target) :
    output j x = ∑ i, H i j * x (indices i) := by
  unfold output
  rw [_root_.sum_apply]
  rfl

lemma entry_four (i j : I) :
    entry indices indices (i,j) ((matrixOp output).comp (matrixOp input)) = C i j := by
  change matrixOp output (matrixOp input (axis (indices i))) (indices j) = _
  rw [matrix_value,output_value,Finset.sum_eq_single i]
  · rw [matrix_value]
    change H i j * (lp.single (E := fun _ : ℕ => ℝ) ∞ (indices i) 1 (indices i) * weight i)
      * weight j = weight i * H i j * weight j
    rw [lp.single_apply_self]
    ring
  · intro k _ h
    rw [matrix_value]
    change H k j * (lp.single (E := fun _ : ℕ => ℝ) ∞ (indices i) 1 (indices k) * weight k) = 0
    rw [lp.single_apply_ne _ _ _ (fun e => h (indices.injective e)),zero_mul,mul_zero]
  simp

lemma input_norm (i : I) : ‖input i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x =>
    (lp.norm_apply_le_norm ENNReal.top_ne_zero x (indices i)).trans_eq (one_mul _).symm)

lemma output_norm (i : I) : ‖output i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [output_value,Real.norm_eq_abs,one_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (out_sum indices x))
  exact Finset.sum_le_sum fun j _ => by rw [abs_mul,absH,one_mul]

lemma radius_sum : (∑ i, Real.sqrt (weight i)) = radius := by
  have hr : Real.sqrt (1+g) = 35307/20000 := by
    rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num [g]
  norm_num [Fin.sum_univ_four,weight,hr,radius]

lemma half_bound (φ : I → E →L[ℝ] ℝ) (hn : ∀ i, ‖φ i‖ ≤ 1) :
    bounded (matrixOp φ) (radius^2) := by
  let p (n) := size (padded φ) (padded unitOut) n ^ ((1:ℝ)/2)
  have hs : HasSum p (∑ i : Fin 4, p i) := by
    rw [Fin.sum_univ_eq_sum_range]
    refine hasSum_sum_of_ne_finset_zero fun i hi => ?_
    have he := Nat.le_of_not_gt (Finset.mem_range.not.mp hi)
    simp [p,size,padded_zero _ he,Real.zero_rpow]
  have hg (i : Fin 4) : p i ≤ Real.sqrt (weight i) := by
    simp only [p,size,padded_val,← Real.sqrt_eq_rpow]
    apply Real.sqrt_le_sqrt
    rw [unitOut,lp.norm_single zero_lt_one,Real.norm_eq_abs,abs_of_pos (weight_pos i)]
    exact mul_le_of_le_one_left (weight_pos i).le (hn i)
  refine ⟨_,_,pad_sum φ unitOut,hs.summable,?_⟩
  have hl := hs.tsum_eq.trans_le ((Finset.sum_le_sum fun i _ => hg i).trans_eq radius_sum)
  have hp : 0 ≤ ∑' i, p i := tsum_nonneg fun i => Real.rpow_nonneg (size_nn _ _ _) _
  change (∑' i, p i) ^ (((1:ℝ)/2)⁻¹) ≤ _
  rw [show ((1:ℝ)/2)⁻¹ = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  exact pow_le_pow_left₀ hp hl 2

theorem any_output {φ : ℕ → Source →L[ℝ] ℝ} {y : ℕ → Target}
    (hs : HasSum (atoms φ y) ((matrixOp output).comp (matrixOp input)))
    (hm : Moment (size φ y) (1/3)) :
    target^3 ≤ magnitude (1/3) (size φ y) := by
  let v (k : ℕ) := root (size φ y k)
  let s := ∑' k, v k
  have ts : Summable v := hm
  have hn (k : ℕ) : 0 ≤ v k := root_nn (size_nn ..)
  have hb : Rep C s s := by
    refine ⟨fun k i => φ k (axis (indices i)),fun k j => y k (indices j),v,
      ?_,ts.hasSum,hn,fun k => ts.le_tsum k (fun i _ => hn i),?_⟩
    · intro i j
      rw [← entry_four i j]
      exact hs.mapL (entry indices indices (i,j))
    · intro k
      have h := cost_entry indices indices φ y k
      rw [Fintype.sum_prod_type] at h
      unfold v
      rw [root_cube (size_nn ..)]
      exact h
  change target^3 ≤ s^(((1:ℝ)/3)⁻¹)
  rw [show ((1:ℝ)/3)⁻¹ = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  exact pow_le_pow_left₀ (by norm_num [target]) (countable hb) _

set_option maxRecDepth 8192 in
theorem hadamard_witness : Exceeds (103313125/100000000) := by
  let A := matrixOp input
  let D := matrixOp output
  obtain ⟨ha,_,hua⟩ := bounded_inf (half_bound _ input_norm)
  obtain ⟨hd,hnd,hud⟩ := bounded_inf (half_bound _ output_norm)
  have hm := output_nonempty ha hd
  have hl : 103313125/100000000 * (radius^2)^2 < nu (D.comp A) (1/3) := by
    refine lt_of_lt_of_le (b := target^3) (by norm_num [radius,target]) (le_csInf hm ?_)
    rintro _ ⟨φ,y,hs,ht,rfl⟩
    exact any_output hs ht
  have hn : 0 < nu A (1/2)*nu D (1/2) := by
    have hu := CondensedAnalytic.OperatorIdeals.C1.upper ha hd
    rw [mul_assoc] at hu
    have hpos : 0 < nu (D.comp A) (1/3) := lt_trans (by norm_num [radius]) hl
    apply pos_of_mul_pos_right (hpos.trans_le hu)
    norm_num
  refine ⟨A,D,ha,hd,hm,hn,(lt_div_iff₀ hn).mpr (lt_of_le_of_lt ?_ hl)⟩
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul hua hud hnd (sq_nonneg _)).trans_eq (sq _).symm) (by norm_num)

end CondensedFrontier.Lower
