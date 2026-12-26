import CondensedApex.UpperTheorem

/-! Pulling back a countable representation of the transposed finite array. -/
noncomputable section
namespace CondensedZenith.Cost
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedAnalytic.LiquidTheory.Approx
open CondensedAnalytic.LiquidTheory.Spectrum

set_option maxRecDepth 4500

variable {I J E G : Type} [DecidableEq J] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {u : I → ℝ} {v : J → ℝ} {s : Finset I} {t p : Finset J}
  {φ : I → E →L[ℝ] ℝ} {z : J → G} {M : I → J → ℝ}

def probe (t : Finset J) (j : J) : (↥t → ℝ) →L[ℝ] ℝ :=
  if h : j ∈ t then ContinuousLinearMap.proj (⟨j,h⟩ : ↥t) else 0

def axisVector (t : Finset J) (j : J) (k : ↥t) : ℝ := if k.val = j then 1 else 0

lemma probe_norm (t : Finset J) (j : J) : ‖probe t j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul,probe]
  split
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mp le_rfl _
  simp

lemma probe_eval {j : J} (hj : j ∈ t) (k : J) :
    probe t j (axisVector t k) = if j = k then 1 else 0 := by
  rw [probe,dite_eq_left hj]
  rfl

lemma measured_sum (θ : (↥t → ℝ) →L[ℝ] ℝ)
    {w : J → G} (hw : ∀ j, ‖w j‖ ≤ 1) :
    ‖∑ j ∈ t, θ (axisVector t j) • w j‖ ≤ ‖θ‖ := by
  let c := fun j => θ (axisVector t j)
  let d := fun j => if 0 ≤ c j then (1:ℝ) else -1
  let x := ∑ j ∈ t, d j • axisVector t j
  have hx : ‖x‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro k
    unfold x
    simp only [Finset.sum_apply,Pi.smul_apply,axisVector,smul_eq_mul,mul_ite,mul_one,mul_zero]
    simp only [sum_ite_eq,k.property,↓reduceIte]
    unfold d
    split <;> norm_num
  have he : θ x = ∑ j ∈ t, ‖c j‖ := by
    rw [show x = _ from rfl,map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul,smul_eq_mul,Real.norm_eq_abs]
    change d j * c j = |c j|
    unfold d
    split
    · rw [abs_of_nonneg (by assumption),one_mul]
    rw [abs_of_neg (by linarith),neg_one_mul]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun j => ‖c j‖) ?_).trans ?_)
  · intro j _
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hw j)
  rw [← he]
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
    ((θ.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _) hx)))

lemma pullback {T : (↥t → ℝ) →L[ℝ] E →L[ℝ] ℝ} {q : ℝ} (h : Fits T q)
    {w : J → G} (hw : ∀ j, ‖w j‖ ≤ 1) :
    Fits (∑ j ∈ t, (T (axisVector t j)).smulRight (w j)) q := by
  obtain ⟨θ,a,h₁,h₂,h₃⟩ := h
  let b := fun i => ∑ j ∈ t, θ i (axisVector t j) • w j
  have hle (i) : size a b i ^ ((1:ℝ)/3) ≤ size θ a i ^ ((1:ℝ)/3) := by
    apply Real.rpow_le_rpow (size_nn ..) _ (by norm_num)
    rw [size,size,mul_comm]
    exact mul_le_mul_of_nonneg_right (measured_sum _ hw) (norm_nonneg _)
  have hm := Summable.of_nonneg_of_le (fun i => Real.rpow_nonneg (size_nn ..) _) hle h₂
  refine ⟨a,b,?_,hm,(hm.tsum_le_tsum hle h₂).trans h₃⟩
  have hs (j) (_ : j ∈ t) :
      HasSum (fun i => (atoms θ a i (axisVector t j)).smulRight (w j))
        ((T (axisVector t j)).smulRight (w j)) := by
    let R : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] G) :=
      (ContinuousLinearMap.smulRightL ℝ E G).flip (w j)
    let L : ((↥t → ℝ) →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
      ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (axisVector t j)
    exact (h₁.map L L.continuous).map R R.continuous
  refine (hasSum_sum hs).congr_fun fun i => ?_
  ext x
  simp [atoms,b,smul_sum,sum_apply,mul_comm,smul_smul]

def reverseTable (u : I → ℝ) (v : J → ℝ) (M : I → J → ℝ) (j : J) (i : I) :=
  v j * (M i j / u i)

omit [DecidableEq J] in
lemma reverse_bound (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hM : ∀ i j, |M i j| ≤ u i) (j : J) (i : I) :
    |reverseTable u v M j i| ≤ v j := by
  rw [reverseTable,abs_mul,abs_div,abs_of_nonneg (hv _),abs_of_nonneg (hu _)]
  exact mul_le_of_le_one_right (hv _) ((div_le_div_of_nonneg_right (hM ..) (hu _)).trans
    (div_self_le_one _))

lemma transpose (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hz : ∀ j, ‖z j‖ ≤ v j) (hM : ∀ i j, |M i j| ≤ u i) (hp : p ⊆ t)
    {q : ℝ} (h : Fits
      (block (probe t) (reverseTable u v M) (fun i => u i • φ i) p s) q) :
    Fits (block φ M z s p) q := by
  let w := fun j => (v j)⁻¹ • z j
  have hw (j) : ‖w j‖ ≤ 1 := by
    rw [show w j = _ from rfl,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (hv _)]
    exact (mul_le_mul_of_nonneg_left (hz _) (inv_nonneg.mpr (hv _))).trans inv_mul_le_one
  have hw' (j) : v j • w j = z j := by
    rcases (hv j).eq_or_lt with h'|h'
    · have hn := norm_le_zero_iff.mp ((hz j).trans h'.ge)
      rw [← h',zero_smul,hn]
    unfold w
    rw [smul_smul,mul_inv_cancel₀ h'.ne',one_smul]
  have hm (i j) : reverseTable u v M j i * u i = v j * M i j := by
    rcases (hu i).eq_or_lt with h'|h'
    · rw [← h',mul_zero,abs_nonpos_iff.mp ((hM i j).trans h'.ge),mul_zero]
    rw [reverseTable,mul_assoc,div_mul_cancel₀ _ h'.ne']
  have hfit := pullback h hw
  suffices ∑ j ∈ t, ((block (probe t) (reverseTable u v M)
      (fun i => u i • φ i) p s) (axisVector t j)).smulRight (w j) =
      block φ M z s p by rwa [this] at hfit
  have hc (i : I) (j : J) :
      column (probe t) (reverseTable u v M) p i (axisVector t j) =
      if j ∈ p then reverseTable u v M j i else 0 := by
    rw [column,_root_.sum_apply]
    have he (k : J) (hk : k ∈ p) :
        (reverseTable u v M k i • probe t k) (axisVector t j) =
        if k = j then reverseTable u v M k i else 0 := by
      simp [probe_eval (hp hk)]
    rw [sum_congr rfl he]
    simp
  unfold block bill
  rw [← sum_subset hp]
  · refine sum_congr rfl fun j hj => ?_
    ext x
    simp only [_root_.sum_apply,ContinuousLinearMap.smulRight_apply,smul_apply,
      smul_eq_mul,hc,ite_eq_left hj,← mul_assoc,hm]
    simp only [column,_root_.sum_apply,smul_apply,smul_eq_mul,mul_assoc,← mul_sum,mul_smul]
    rw [smul_comm,hw']
  intro j _ hj
  ext x
  simp [_root_.sum_apply,hc,hj]

end CondensedZenith.Cost
