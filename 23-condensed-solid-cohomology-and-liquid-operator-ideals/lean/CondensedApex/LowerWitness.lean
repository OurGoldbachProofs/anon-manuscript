import CondensedApex.LowerExtension

/-! A four-coordinate transfer criterion on the actual operator price sets. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
noncomputable section
namespace CondensedApex.Lower
open CondensedFrontier.Lower
open CondensedAnalytic.LiquidTheory.Price hiding weight
open CondensedAnalytic.LiquidTheory.Rigidity CondensedAnalytic.LiquidTheory.Mixed
open CondensedAnalytic.LiquidTheory.Approx CondensedAnalytic.LiquidTheory.Spectrum
open CondensedAnalytic.LiquidTheory.ProductIdeal CondensedAnalytic.OperatorIdeals.C1
open CondensedDeep
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def rescale (w : Vec) (φ : I → E →L[ℝ] ℝ) (i : I) := (w i / weight i) • φ i
def opAt (w : Vec) (φ : I → E →L[ℝ] ℝ) := matrixOp (rescale w φ)

lemma readout (w : Vec) (φ : I → E →L[ℝ] ℝ) (z : E) (i : I) :
    opAt w φ z (indices i) = φ i z * w i := by
  rw [opAt,matrix_value,rescale,_root_.smul_apply,smul_eq_mul]
  have := weight_pos i
  field_simp

lemma read_product (w u : Vec) (i j : I) :
    entry indices indices (i,j) ((opAt u output).comp (opAt w input)) = w i * H i j * u j := by
  change opAt u output (opAt w input (axis (indices i))) (indices j) = _
  rw [readout,output_value,Finset.sum_eq_single i]
  · rw [readout]
    change H i j * (lp.single (E := fun _ : ℕ => ℝ) ∞ (indices i) 1 (indices i)*w i)*u j = _
    rw [lp.single_apply_self]
    ring
  · intro k _ h
    rw [readout]
    change H k j * (lp.single (E := fun _ : ℕ => ℝ) ∞ (indices i) 1 (indices k)*w k) = 0
    rw [lp.single_apply_ne _ _ _ (fun e => h (indices.injective e)),zero_mul,mul_zero]
  simp

lemma price_at {w : Vec} (hw : ∀ i, 0 ≤ w i)
    (φ : I → E →L[ℝ] ℝ) (hn : ∀ i, ‖φ i‖ ≤ 1) :
    bounded (opAt w φ) ((∑ i, Real.sqrt (w i))^2) := by
  let v := rescale w φ
  let p (n) := size (padded v) (padded unitOut) n ^ ((1:ℝ)/2)
  have hs : HasSum p (∑ i : Fin 4, p i) := by
    rw [Fin.sum_univ_eq_sum_range]
    refine hasSum_sum_of_ne_finset_zero fun i hi => ?_
    have he := Nat.le_of_not_gt (Finset.mem_range.not.mp hi)
    simp [p,size,padded_zero _ he,Real.zero_rpow]
  have hg (i : I) : p i ≤ Real.sqrt (w i) := by
    simp only [p,size,padded_val,← Real.sqrt_eq_rpow]
    apply Real.sqrt_le_sqrt
    rw [unitOut,lp.norm_single zero_lt_one,Real.norm_eq_abs,abs_of_pos (weight_pos i)]
    have hv : ‖v i‖ ≤ w i/weight i := by
      change ‖(w i/weight i) • φ i‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (hw i) (weight_pos i).le)]
      exact mul_le_of_le_one_right (div_nonneg (hw i) (weight_pos i).le) (hn i)
    exact (le_div_iff₀ (weight_pos i)).mp hv
  refine ⟨_,_,pad_sum v unitOut,hs.summable,?_⟩
  change (∑' i, p i) ^ (((1:ℝ)/2)⁻¹) ≤ _
  rw [show ((1:ℝ)/2)⁻¹ = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast,hs.tsum_eq]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (size_nn ..) _)
    (Finset.sum_le_sum fun i _ => hg i) _

theorem test_four {w u : Vec} {N : Mat} {k S : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, 0 ≤ u i)
    (hN : ∀ i j, w i * H i j * u j = N i j)
    (ht : ∀ s, Rep N s s → S ≤ s)
    (hk : 0 < k)
    (hc : k * ((∑ i, Real.sqrt (w i))^2 * (∑ i, Real.sqrt (u i))^2) < S^3) :
    Exceeds k := by
  let A := opAt w input
  let D := opAt u output
  obtain ⟨ha,_,hua⟩ := bounded_inf (price_at hw _ input_norm)
  obtain ⟨hd,hnd,hud⟩ := bounded_inf (price_at hu _ output_norm)
  have hm := output_nonempty ha hd
  have hl : S^3 ≤ nu (D.comp A) (1/3) := by
    refine le_csInf hm ?_
    rintro _ ⟨φ,y,hs,hv,rfl⟩
    let v (j : ℕ) := root (size φ y j)
    let s := ∑' j, v j
    have ts : Summable v := hv
    have hn (j : ℕ) : 0 ≤ v j := root_nn (size_nn ..)
    change S^3 ≤ s^(((1:ℝ)/3)⁻¹)
    rw [show ((1:ℝ)/3)⁻¹ = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    apply (Odd.strictMono_pow (by decide : Odd 3)).monotone
    apply ht
    refine ⟨fun j i => φ j (axis (indices i)),fun j i => y j (indices i),v,
      ?_,ts.hasSum,hn,fun j => ts.le_tsum j (fun i _ => hn i),?_⟩
    · intro i j
      rw [← hN,← read_product]
      exact hs.mapL (entry indices indices (i,j))
    · intro j
      have h := cost_entry indices indices φ y j
      rw [Fintype.sum_prod_type] at h
      unfold v
      rw [root_cube (size_nn ..)]
      exact h
  have hpos : 0 < nu (D.comp A) (1/3) :=
    lt_of_le_of_lt (by positivity) (hc.trans_le hl)
  have hn : 0 < nu A (1/2)*nu D (1/2) := by
    have h := CondensedAnalytic.OperatorIdeals.C1.upper ha hd
    rw [mul_assoc] at h
    apply pos_of_mul_pos_right (hpos.trans_le h)
    norm_num
  exact ⟨A,D,ha,hd,hm,hn,(lt_div_iff₀ hn).mpr
    ((mul_le_mul_of_nonneg_left (mul_le_mul hua hud hnd (sq_nonneg _)) hk.le).trans_lt
      (hc.trans_le hl))⟩

theorem crossing : Exceeds (103313168548090334320/10^20) := by
  refine test_four (w := W) (u := W) (N := M) (S := cutoff) (fun i => (Wpos i).le)
    (fun i => (Wpos i).le) (fun _ _ => rfl) (fun _ h => series_bound h) (by norm_num) ?_
  have hi : Real.sqrt (headRoot^2) = headRoot := Real.sqrt_sq (by norm_num [headRoot])
  norm_num [Fin.sum_univ_four,W,hi,cutoff]
  norm_num [headRoot]

end CondensedApex.Lower
