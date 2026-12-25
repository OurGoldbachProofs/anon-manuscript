import PoissonMaster.SchurBins
import PoissonMaster.Wall
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Set
namespace PoissonMaster.Schur

/-- Weight hypotheses are imposed only in the open interval. -/
structure Admissible (a : ℝ → ℝ) : Prop where
  measurable : Measurable a
  mono : MonotoneOn a (Ioo 0 1)
  pos : ∀ x ∈ Ioo (0:ℝ) 1, 0 < a x
  reciprocal : ∀ᵐ x ∂volume.restrict (Ioo 0 1), 1 ≤ a x * a (1-x)

def q (a : ℝ → ℝ) (x : ℝ) := 1 / (mult x + (1-x)*a x/(2*x))
def weight (a : ℝ → ℝ) (x : ℝ) := (1-x)*q a x

theorem q_bounds {a : ℝ → ℝ} (h : Admissible a) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ q a x ∧ q a x ≤ 47/100 := by
  have he := mult_pos hx.1 hx.2
  have hp : 0 ≤ (1-x)*a x/(2*x) := by
    rcases hx.1.eq_or_lt with h0|h0
    · simp [← h0]
    rcases hx.2.eq_or_lt with h1|h1
    · simp [h1]
    exact div_nonneg (mul_nonneg (by linarith) (h.pos x ⟨h0,h1⟩).le) (by positivity)
  unfold q
  have hh : 0 < mult x+(1-x)*a x/(2*x) := by linarith
  exact ⟨by positivity, (div_le_iff₀ hh).mpr (by linarith)⟩

theorem weight_bounds {a : ℝ → ℝ} (h : Admissible a) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ weight a x ∧ weight a x ≤ (1-x)*(47/100) :=
  ⟨mul_nonneg (sub_nonneg.mpr hx.2) (q_bounds h x hx).1,
   mul_le_mul_of_nonneg_left (q_bounds h x hx).2 (sub_nonneg.mpr hx.2)⟩

theorem q_measurable {a : ℝ → ℝ} (h : Admissible a) : Measurable (q a) := by
  have := h.measurable
  unfold q mult eval
  fun_prop

theorem q_integrable {a : ℝ → ℝ} (h : Admissible a) :
    IntervalIntegrable (q a) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  apply Integrable.mono' (g := fun _ => 47/100) (integrableOn_const measure_Icc_lt_top.ne)
    (q_measurable h).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (q_bounds h x hx).1]
  exact (q_bounds h x hx).2

theorem weight_integrable {a : ℝ → ℝ} (h : Admissible a)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    IntervalIntegrable (weight a) volume x y := by
  have hi : IntervalIntegrable (weight a) volume 0 1 :=
    (q_integrable h).continuousOn_mul (g := fun x => 1-x) (by fun_prop)
  apply hi.mono_set
  rw [uIcc_of_le hxy, uIcc_of_le zero_le_one]
  exact Icc_subset_Icc hx hy

/-- The inverse matrix quadratic form increases on decreasing either diagonal.
Both coordinate differences are nonnegative multiples of squares. -/
def inverseForm (k l u v : ℝ) := (u^2*l+v^2*k-u*v)/(k*l-1/4)

theorem inverse_mono {k l K L u v : ℝ} (hk : 100/47 < k) (hl : 100/47 < l)
    (hK : k ≤ K) (hL : l ≤ L) : inverseForm K L u v ≤ inverseForm k l u v := by
  have h₁ : 0 < k*l-1/4 := by
    nlinarith only [hk, hl, mul_pos (sub_pos.mpr hk) (sub_pos.mpr hl)]
  have h₂ : 0 < k*L-1/4 :=
    h₁.trans_le (sub_le_sub (mul_le_mul_of_nonneg_left hL (by linarith : 0 ≤ k)) le_rfl)
  have h₃ : 0 < K*L-1/4 :=
    h₂.trans_le (sub_le_sub (mul_le_mul_of_nonneg_right hK (by linarith : 0 ≤ L)) le_rfl)
  unfold inverseForm
  apply le_trans (b := (u^2*L+v^2*k-u*v)/(k*L-1/4))
  · rw [div_le_div_iff₀ h₃ h₂]
    linarith only [mul_nonneg (sub_nonneg.mpr hK) (sq_nonneg (2*u*L-v))]
  · rw [div_le_div_iff₀ h₂ h₁]
    linarith only [mul_nonneg (sub_nonneg.mpr hL) (sq_nonneg (2*v*k-u))]

theorem diagonal_bound {k l z : ℝ} (u v : ℝ) (hk : 100/47 < k) (hl : 100/47 < l)
    (hz : 0 < z) :
    u^2 / (k+z/2) + v^2 / (l+1/(2*z)) ≤ inverseForm k l u v := by
  have hk' : 0 < k := by linarith
  have hl' : 0 < l := by linarith
  have hkl : 0 < k*l-1/4 := by
    nlinarith only [hk, hl, mul_pos (sub_pos.mpr hk) (sub_pos.mpr hl)]
  unfold inverseForm
  rw [le_div_iff₀ hkl]
  have h := pairedSquare u v k l z
  field_simp
  linarith only [h, sq_nonneg (u*(2*l*z+1)-v*(2*k+z))]

theorem pair_bound {j : ℕ} (hj : j < 1024) {a : ℝ → ℝ} (h : Admissible a)
    {x : ℝ} (ha : edge j ≤ x) (hb : x ≤ edge (j+1)) (hx : 0 < x)
    (hy : x ≤ 1/2) (hr : 1 ≤ a x * a (1-x)) :
    weight a x + weight a (1-x) ≤ (pairCost j:ℝ)/unit := by
  have hv : 0 < 1-x := by linarith
  have hu := h.pos x ⟨hx, by linarith⟩
  have hw := h.pos (1-x) ⟨hv, by linarith⟩
  have h₁ := mult_pos hx.le (by linarith)
  have h₂ := mult_pos hv.le (by linarith)
  have h₃ := kval_pos (valid j hj).left
  have h₄ := kval_pos (valid j hj).right
  let z := (1-x)*a x/x
  have hz : 0 < z := by unfold z; positivity
  have hs : 1/(2*z) ≤ x*a (1-x)/(2*(1-x)) := by
    unfold z
    field_simp
    linarith only [hr]
  have hrest : weight a x + weight a (1-x) ≤
      inverseForm (mult x) (mult (1-x)) (Real.sqrt (1-x)) (Real.sqrt x) := by
    apply le_trans _ (diagonal_bound _ _ h₁ h₂ hz)
    unfold weight q
    rw [sub_sub_cancel, Real.sq_sqrt hx.le, Real.sq_sqrt hv.le,
      show z/2 = (1-x)*a x/(2*x) by unfold z; ring,
      ← mul_div_assoc, ← mul_div_assoc, mul_one, mul_one]
    apply add_le_add le_rfl
    exact div_le_div_of_nonneg_left hx.le (add_pos (by linarith) (by positivity))
      (add_le_add le_rfl hs)
  have hback := reflect hj
  have hm := inverse_mono (u := Real.sqrt (1-x)) (v := Real.sqrt x) h₃ h₄
    (klower (by omega) x ha hb)
    (klower (by unfold m; omega) (1-x) (by linarith [hback.1]) (by linarith [hback.2]))
  apply (hrest.trans hm).trans
  apply le_trans _ (pair_round hj)
  unfold inverseForm
  rw [Real.sq_sqrt hx.le, Real.sq_sqrt hv.le, mul_comm (Real.sqrt (1-x))]
  apply div_le_div_of_nonneg_right
  · exact sub_le_sub (add_le_add
      (mul_le_mul_of_nonneg_right (sub_le_sub_left ha 1) (by linarith))
      (mul_le_mul_of_nonneg_right hb (by linarith))) (root_bound hj ha hy)
  · nlinarith only [h₃,h₄,mul_pos (sub_pos.mpr h₃) (sub_pos.mpr h₄)]

theorem right_bound {j : ℕ} (hj : j < 1024) {a : ℝ → ℝ} (h : Admissible a)
    {x : ℝ} (ha : edge j ≤ x) (hb : x ≤ edge (j+1)) (hx : 0 < x)
    (hy : x ≤ 1/2) (hr : 1 ≤ a x * a (1-x)) :
    weight a (1-x) ≤ (rightCost j:ℝ)/unit := by
  have hv : 0 < 1-x := by linarith
  have hu := h.pos x ⟨hx, by linarith⟩
  have hw := h.pos (1-x) ⟨hv, by linarith⟩
  have hmono := h.mono (show x ∈ Ioo (0:ℝ) 1 from ⟨hx, by linarith⟩)
    (show 1-x ∈ Ioo (0:ℝ) 1 from ⟨hv, by linarith⟩) (by linarith)
  have hge : 1 ≤ a (1-x) := by nlinarith only [hmono,hw,hr]
  have hback := reflect hj
  have hk := klower (j := m-j-1) (by unfold m; omega) (1-x) (by linarith [hback.1]) (by linarith [hback.2])
  have hp := kval_pos (valid j hj).right
  have hpos : 0 < 1-edge j := by linarith
  have hdiv : edge j / (2*(1-edge j)) ≤ x*a (1-x)/(2*(1-x)) :=
    div_le_div₀ (by positivity) (ha.trans (le_mul_of_one_le_right hx.le hge))
      (by positivity) (by linarith)
  unfold weight q
  rw [sub_sub_cancel, ← mul_div_assoc, mul_one]
  apply le_trans _ (right_round hj)
  exact div_le_div₀ (edge_pos _) hb (add_pos_of_pos_of_nonneg (by linarith)
    (div_nonneg (edge_pos _) (by positivity))) (add_le_add hk hdiv)

end PoissonMaster.Schur
