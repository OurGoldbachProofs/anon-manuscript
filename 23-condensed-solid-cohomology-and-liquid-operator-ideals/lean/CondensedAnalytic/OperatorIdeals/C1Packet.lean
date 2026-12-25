import CondensedAnalytic.OperatorIdeals.C1Groups

/-! A decomposition into shared row directions and a residual family of
functionals, with one weighted estimate for the whole family. -/
noncomputable section
namespace CondensedAnalytic.OperatorIdeals.C1
open CondensedAnalytic.LiquidTheory.Price Finset
variable {I J E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {u : I → ℝ} {v : J → ℝ} {s : Finset I} {t : Finset J}
  {φ : I → E →L[ℝ] ℝ} {z : J → G} {C : I → J → ℝ}
  {T S : E →L[ℝ] G} {K L K' L' : ℝ}

def column (φ : I → E →L[ℝ] ℝ) (C : I → J → ℝ) (s : Finset I) (j : J) : E →L[ℝ] ℝ :=
  ∑ i ∈ s, C i j • φ i

def bill (z : J → G) (t : Finset J) (R : J → E →L[ℝ] ℝ) : E →L[ℝ] G :=
  ∑ j ∈ t, (R j).smulRight (z j)

def block (φ : I → E →L[ℝ] ℝ) (C : I → J → ℝ) (z : J → G) (s : Finset I)
    (t : Finset J) := bill z t (column φ C s)

def Packed (v : J → ℝ) (z : J → G) (t : Finset J) (T : E →L[ℝ] G) (K L : ℝ) :=
  ∃ R : J → E →L[ℝ] ℝ, Fits (T-bill z t R) K ∧
    (∑ j ∈ t, root (v j)*‖R j‖) ≤ L * pay v t

lemma bill_add (z : J → G) (t : Finset J) (R R' : J → E →L[ℝ] ℝ) :
    bill z t (R+R') = bill z t R + bill z t R' := by
  unfold bill
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  ext x
  simp [add_smul]

lemma bill_sub (z : J → G) (t : Finset J) (R R' : J → E →L[ℝ] ℝ) :
    bill z t (R-R') = bill z t R - bill z t R' := by
  rw [eq_sub_iff_add_eq,← bill_add,sub_add_cancel]

lemma bill_shared (z : J → G) (t : Finset J) (f : E →L[ℝ] ℝ) (d : J → ℝ) :
    bill z t (fun j => d j • f) = f.smulRight (∑ j ∈ t, d j • z j) := by
  ext x
  simp only [bill,_root_.sum_apply,ContinuousLinearMap.smulRight_apply,
    smul_apply,smul_sum,smul_eq_mul,smul_smul]
  exact sum_congr rfl fun j _ => by rw [mul_comm]

lemma block_rows [DecidableEq I] {p : Finset I} (h : p ⊆ s) :
    block φ C z s t = block φ C z p t + block φ C z (s \ p) t := by
  unfold block
  rw [← bill_add]
  congr 1
  funext j
  rw [Pi.add_apply,add_comm]
  exact (sum_sdiff h).symm

lemma block_cols [DecidableEq J] {p : Finset J} (h : p ⊆ t) :
    block φ C z s t = block φ C z s p + block φ C z s (t \ p) := by
  rw [add_comm]
  exact (sum_sdiff h).symm

lemma Packed.mono (hv : ∀ j, 0 ≤ v j) (h : Packed v z t T K L)
    (hk : K ≤ K') (hl : L ≤ L') : Packed v z t T K' L' := by
  obtain ⟨R,hR,hb⟩ := h
  exact ⟨R,hR.mono hk,hb.trans (mul_le_mul_of_nonneg_right hl (pay_nn hv _))⟩

lemma Packed.add (hv : ∀ j, 0 ≤ v j) (h : Packed v z t T K L)
    (h' : Packed v z t S K' L') : Packed v z t (T+S) (K+K') (L+L') := by
  obtain ⟨R,hR,hb⟩ := h
  obtain ⟨R',hR',hb'⟩ := h'
  refine ⟨R+R',?_,?_⟩
  · rw [bill_add,add_sub_add_comm]
    exact hR.add hR'
  rw [add_mul]
  refine le_trans ?_ (add_le_add hb hb')
  rw [← sum_add_distrib]
  exact sum_le_sum fun j _ => by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (root_nn (hv j))

lemma column_norm (hφ : ∀ i, ‖φ i‖ ≤ 1) (s : Finset I) (j : J) :
    ‖column φ C s j‖ ≤ ∑ i ∈ s, |C i j| := by
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hφ i)

lemma pack_none (hv : ∀ j, 0 ≤ v j) (hφ : ∀ i, ‖φ i‖ ≤ 1)
    (hC : ∀ i ∈ s, ∀ j ∈ t, |C i j| ≤ u i) :
    Packed v z t (block φ C z s t) 0 (mass u s) := by
  refine ⟨column φ C s,?_,?_⟩
  · rw [block,sub_self]
    exact Fits.zero
  rw [mul_comm,pay,sum_mul]
  exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
    ((column_norm hφ s j).trans (sum_le_sum fun i hi => hC i hi j hj)) (root_nn (hv j))

lemma pack_group (hs : s.card = batch) (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hφ : ∀ i, ‖φ i‖ ≤ 1) (hz : ∀ j, ‖z j‖ ≤ v j)
    (hC : ∀ i ∈ s, ∀ j ∈ t, |C i j| ≤ u i) :
    Packed v z t (block φ C z s t)
      (root (mass u s) * root (mass v t)) ((1-contraction)*mass u s) := by
  obtain ⟨e,d,he,hd,hsave⟩ := batch_saving hs t C hC (fun j => root (v j))
    (fun j => root_nn (hv j))
  let f := ∑ i ∈ s, (e i*u i) • φ i
  have hf : ‖f‖ ≤ mass u s := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro i _
    rw [norm_smul,Real.norm_eq_abs,abs_mul,he,one_mul,abs_of_nonneg (hu i)]
    exact mul_le_of_le_one_right (hu _) (hφ i)
  have hd' : ‖∑ j ∈ t, d j • z j‖ ≤ mass v t := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro j hj
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hd j hj)).trans (hz j)
  let D (j) := d j • f
  refine ⟨column φ C s - D,?_,?_⟩
  · rw [block,bill_sub,sub_sub_cancel,bill_shared z t f d,← root_mul (mass_nn hu _)
      (mass_nn hv _)]
    exact (Fits.atom ..).mono (root_mono (by positivity)
      (mul_le_mul hf hd' (norm_nonneg _) (mass_nn hu _)))
  refine le_trans ?_ hsave
  apply sum_le_sum
  intro j _
  refine mul_le_mul_of_nonneg_left ?_ (root_nn (hv j))
  have hr : (column φ C s - D) j =
      column φ (fun i l => C i l-d l*(e i*u i)) s j := by
    ext x
    simp [D,f,column,mul_sum,sum_sub_distrib,sub_mul,mul_assoc]
  rw [hr]
  exact column_norm hφ s j

end CondensedAnalytic.OperatorIdeals.C1
