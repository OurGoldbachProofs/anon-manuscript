import CondensedAnalytic.OperatorIdeals.C1Exact

/-! Both attaining decompositions, and a Banach operator witness with
a certified rational lower bound on the composition constant. -/
noncomputable section
open CondensedAnalytic.LiquidTheory.Rigidity CondensedAnalytic.LiquidTheory.Mixed CondensedAnalytic.LiquidTheory.Approx CondensedAnalytic.LiquidTheory.Spectrum CondensedAnalytic.LiquidTheory.ProductIdeal CondensedAnalytic.LiquidTheory.Price
open scoped ENNReal
namespace CondensedAnalytic.OperatorIdeals.C1

theorem attained {A B : ℝ} (hB : 0 < B) (hAB : B ≤ A) :
    ∃ x y z t : ℝ, x*t = y*z ∧
      (A^2-x)*(-(B^2)-t) = (A*B-y)*(A*B-z) ∧
      root (norm4 x y z t) + root (norm4 (A^2-x) (A*B-y) (A*B-z) (-(B^2)-t)) =
        price A B := by
  have hA := hB.trans_le hAB
  have hp := sq_nonneg A
  have hq := mul_nonneg hA.le hB.le
  have hr := sq_nonneg B
  unfold price
  rcases le_total (root (A*(A+B)) + root (B*(A+B))) (root ((A+B)^2) + root (2*B^2)) with h|h
  · rw [min_eq_left h]
    refine ⟨A^2,A*B,0,0,by ring,by ring,?_⟩
    congr 1
    · congr 1
      simp [norm4,abs_of_nonneg hp,abs_of_nonneg hq]
      ring
    · congr 1
      simp [norm4,abs_of_nonneg hq,abs_of_nonneg hr]
      ring
  rw [min_eq_right h]
  refine ⟨A^2,A*B,A*B,B^2,by ring,by ring,?_⟩
  have hm : norm4 (A^2) (A*B) (A*B) (B^2) = (A+B)^2 := by
    simpa only [norm4,abs_neg] using total hB hAB
  rw [hm]
  congr 2
  simp [norm4,show -(B^2)-B^2 = -(2*B^2) by ring,abs_of_nonneg (by positivity : 0 ≤ 2*B^2)]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def wt (A B : ℝ) (i : Fin 2) := if i = 0 then A else B

def point (A B : ℝ) (i : Fin 2) : Target := lp.single 1 (two i) (wt A B i)

def op (A B : ℝ) (φ : Fin 2 → E →L[ℝ] ℝ) : E →L[ℝ] Target :=
  ∑ i, (φ i).smulRight (point A B i)

lemma op_apply (A B : ℝ) (φ : Fin 2 → E →L[ℝ] ℝ) (x : E) (i : Fin 2) :
    op A B φ x (two i) = φ i x * wt A B i := by
  simp only [op,_root_.sum_apply,ContinuousLinearMap.smulRight_apply,lp.coeFn_sum,
    Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,point,smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [lp.single_apply_self]
  · intro j _ h
    rw [lp.single_apply_ne _ _ _ (fun he => h.symm (two.injective he)),mul_zero]
  simp

def bounded (T : E →L[ℝ] Target) (L : ℝ) :=
  ∃ (φ : ℕ → E →L[ℝ] ℝ) (y : ℕ → Target), HasSum (atoms φ y) T ∧
    Moment (size φ y) (1/2) ∧ magnitude (1/2) (size φ y) ≤ L

lemma op_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (φ : Fin 2 → E →L[ℝ] ℝ) (h : ∀ i, ‖φ i‖ ≤ 1) :
    bounded (op (a^2) (b^2) φ) ((a+b)^2) := by
  let g (n) := size (padded φ) (padded (point (a^2) (b^2))) n ^ ((1:ℝ)/2)
  have hs : HasSum g (∑ i : Fin 2, g i) := by
    rw [Fin.sum_univ_eq_sum_range]
    refine hasSum_sum_of_ne_finset_zero fun i hi => ?_
    have he := Nat.le_of_not_gt (Finset.mem_range.not.mp hi)
    simp [g,size,padded_zero _ he,Real.zero_rpow]
  have hg (i : Fin 2) : g i ≤ Real.sqrt (wt (a^2) (b^2) i) := by
    have hw : 0 ≤ wt (a^2) (b^2) i := by unfold wt; split <;> positivity
    simp only [g,size,padded_val,← Real.sqrt_eq_rpow]
    apply Real.sqrt_le_sqrt
    rw [point,lp.norm_single zero_lt_one,Real.norm_eq_abs,abs_of_nonneg hw]
    exact mul_le_of_le_one_left hw (h i)
  have hw : (∑ i : Fin 2, Real.sqrt (wt (a^2) (b^2) i)) = a+b := by
    simp [Fin.sum_univ_two,wt,Real.sqrt_sq ha,Real.sqrt_sq hb]
  refine ⟨_,_,pad_sum φ (point (a^2) (b^2)),hs.summable,?_⟩
  have hl := hs.tsum_eq.trans_le ((Finset.sum_le_sum fun i _ => hg i).trans_eq hw)
  have hn : 0 ≤ ∑' i, g i := tsum_nonneg fun i => Real.rpow_nonneg (size_nn _ _ _) _
  change (∑' i, g i) ^ (((1:ℝ)/2)⁻¹) ≤ _
  rw [show ((1:ℝ)/2)⁻¹ = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  exact pow_le_pow_left₀ hn hl 2

lemma block_entry (A B : ℝ) (i j : Fin 2) :
    entry two two (i,j) ((op A B probeB).comp (op A B probeA)) =
      if i = 0 then (if j = 0 then A^2 else A*B) else
        (if j = 0 then A*B else -(B^2)) := by
  change op A B probeB (op A B probeA (axis (two i))) (two j) = _
  rw [op_apply,probeB_apply,op_apply,op_apply,probeA_axis,probeA_axis]
  fin_cases i <;> fin_cases j <;> norm_num [wt] <;> ring

theorem output_lower {A B : ℝ} (hB : 0 < B) (hAB : B ≤ A)
    {φ : ℕ → Source →L[ℝ] ℝ} {y : ℕ → Target}
    (hs : HasSum (atoms φ y) ((op A B probeB).comp (op A B probeA)))
    (hm : Moment (size φ y) (1/3)) :
    (price A B)^3 ≤ magnitude (1/3) (size φ y) := by
  let v (i) := root (size φ y i)
  let x (k l : Fin 2) (i : ℕ) := entry two two (k,l) (atoms φ y i)
  have he (k l : Fin 2) : HasSum (x k l)
      (if k = 0 then (if l = 0 then A^2 else A*B) else
        (if l = 0 then A*B else -(B^2))) := by
    rw [← block_entry A B k l]
    exact hs.mapL (entry two two (k,l))
  have hx (i) : x 0 0 i * x 1 1 i = x 0 1 i * x 1 0 i := by
    have ha (k l) : x k l i = φ i (axis (two k)) * y i (two l) := rfl
    simp only [ha]
    ring
  have hb (i) : norm4 (x 0 0 i) (x 0 1 i) (x 1 0 i) (x 1 1 i) ≤ (v i)^3 := by
    have h := cost_entry two two φ y i
    simp only [Fintype.sum_prod_type,Fin.sum_univ_two] at h
    unfold norm4 v
    rw [root_cube (size_nn ..),add_assoc _ (|x 1 0 i|)]
    exact h
  have h : price A B ≤ ∑' i, v i :=
    series_lower hB hAB (by simpa using he 0 0) (by simpa using he 0 1)
      (by simpa using he 1 0) (by simpa using he 1 1) hx
      (fun i => root_nn (size_nn ..)) hm hb
  have hA := hB.trans_le hAB
  have hp : 0 ≤ price A B :=
    le_min (add_nonneg (root_nn (by positivity)) (root_nn (by positivity)))
      (add_nonneg (root_nn (by positivity)) (root_nn (by positivity)))
  change _ ≤ (∑' i, v i) ^ (((1:ℝ)/3)⁻¹)
  rw [show ((1:ℝ)/3)⁻¹ = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  exact pow_le_pow_left₀ hp h 3

lemma rational_root {x y : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x) (he : x^3 ≤ y) :
    x ≤ root y := (pow_le_pow_iff_left₀ hx (root_nn hy) (by decide : 3 ≠ 0)).mp
      (he.trans_eq (root_cube hy).symm)

lemma rational_price :
    (103071981/100000000:ℝ) * ((4741+3046)^2)^2 < (price (4741^2) (3046^2))^3 := by
  have hp : 15590992917829/100000000 ≤ price (4741^2) (3046^2) := by
    apply le_min
    · refine le_trans (b := 8936859027757/100000000 + 6654133908972/100000000)
        (by norm_num) (add_le_add ?_ ?_) <;> apply rational_root <;> norm_num
    · refine le_trans (b := 10027897223815/100000000 + 5563095694014/100000000)
        (by norm_num) (add_le_add ?_ ?_) <;> apply rational_root <;> norm_num
  exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hp 3)

theorem witness :
    ∃ (A : Source →L[ℝ] Target) (D : Target →L[ℝ] Target), D.comp A ≠ 0 ∧
      bounded A ((4741+3046)^2) ∧ bounded D ((4741+3046)^2) ∧
      ∀ (φ : ℕ → Source →L[ℝ] ℝ) (y : ℕ → Target),
        HasSum (atoms φ y) (D.comp A) → Moment (size φ y) (1/3) →
          (103071981/100000000:ℝ) * ((4741+3046)^2)^2 < magnitude (1/3) (size φ y) := by
  refine ⟨op (4741^2) (3046^2) probeA,op (4741^2) (3046^2) probeB,?_,
    op_bound (by norm_num) (by norm_num) _ ?_, op_bound (by norm_num) (by norm_num) _ ?_,
    fun _ _ hs hm => rational_price.trans_le (output_lower (by norm_num) (by norm_num) hs hm)⟩
  · intro he
    have h := block_entry (4741^2) (3046^2) 0 0
    rw [he,map_zero] at h
    norm_num at h
  · intro i
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x =>
      (lp.norm_apply_le_norm ENNReal.top_ne_zero x (two i)).trans_eq (one_mul _).symm)
  intro i
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  have h := out_sum two x
  rw [Fin.sum_univ_two] at h
  rw [one_mul,probeB_apply,Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  split <;> simpa using h

end CondensedAnalytic.OperatorIdeals.C1
