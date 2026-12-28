import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

namespace Heat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

def center (p : Fin n → E) := (n:ℝ)⁻¹ • ∑ i, p i
def scatter (p : Fin n → E) : ℝ := (∑ i, ∑ j, ‖p i-p j‖^2) / (2*(n:ℝ))

theorem squares (p : Fin n → E) (x : E) :
    ∑ i, ‖x-p i‖^2 = (n:ℝ)*‖x‖^2 + (∑ i, ‖p i‖^2) - 2*inner ℝ x (∑ i, p i) := by
  simp only [norm_sub_sq_real,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.mul_sum,inner_sum]
  ring

theorem variance (hn : 0 < n) (p : Fin n → E) (x : E) :
    ∑ i, ‖x-p i‖^2 = (n:ℝ)*‖x-center p‖^2 + scatter p := by
  have h : (0:ℝ) < n := by exact_mod_cast hn
  rw [squares,scatter,center,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by positivity),real_inner_smul_right]
  simp_rw [squares]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,← sum_inner,
      real_inner_self_eq_norm_sq]
  field_simp
  ring

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

def bump (a : ℝ) (p x : E) := Real.exp (-a*‖x-p‖^2)

theorem product (hn : 0 < n) (p : Fin n → E) {a : ℝ} (ha : 0 < a) :
    (∫ x, ∏ i, bump a (p i) x) = Real.exp (-a * scatter p) *
      (Real.pi / (a*n)) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
  have h (x : E) : (∏ i, bump a (p i) x) =
      Real.exp (-a * scatter p) * Real.exp (-(a*n)*‖x+ -center p‖^2) := by
    unfold bump
    rw [← Real.exp_sum,← Finset.mul_sum,variance hn,← Real.exp_add,← sub_eq_add_neg]
    congr 1
    ring
  simp_rw [h]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add_right_eq_self (fun x : E => Real.exp (-(a*n)*‖x‖^2)) (-center p),
    GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity : 0 < a*n)]

theorem product_integrable (hn : 0 < n) (p : Fin n → E) {a : ℝ} (ha : 0 < a) :
    MeasureTheory.Integrable (fun x => ∏ i, bump a (p i) x) MeasureTheory.volume := by
  by_contra h
  have he := (MeasureTheory.integral_undef h).symm.trans (product hn p ha)
  exact (ne_of_lt (by positivity)) he

variable {ι : Type*} [Fintype ι]

def internal (n : ℕ) (a : ℝ) (w : ι → ℝ) (p : ι → E) :=
  ∫ x, (∑ i, w i * bump a (p i) x) ^ n

theorem expansion (hn : 0 < n) {a : ℝ} (ha : 0 < a) (w : ι → ℝ) (p : ι → E) :
    internal n a w p =
      ∑ f : Fin n → ι, (∏ i, w (f i)) * (Real.exp (-a * scatter (p ∘ f)) *
        (Real.pi / (a*n)) ^ ((Module.finrank ℝ E : ℝ) / 2)) := by
  classical
  unfold internal
  simp_rw [Fintype.sum_pow,Finset.prod_mul_distrib]
  change (∫ x, ∑ f : Fin n → ι, (∏ i, w (f i)) * (∏ i, bump a ((p ∘ f) i) x)) = _
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun f _ =>
    (product_integrable hn (p ∘ f) ha).const_mul (∏ i, w (f i)))]
  exact Finset.sum_congr rfl fun f _ => by
    rw [MeasureTheory.integral_const_mul,product hn (p ∘ f) ha]

/-- Every positive integer internal energy of a finite Gaussian mixture increases. -/
theorem compare (hn : 0 < n) {a : ℝ} (ha : 0 < a) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {p q : ι → E} (hc : ∀ i j, dist (q i) (q j) ≤ dist (p i) (p j)) :
    internal n a w p ≤ internal n a w q := by
  rw [expansion hn ha,expansion hn ha]
  apply Finset.sum_le_sum
  intro f _
  have h : scatter (q ∘ f) ≤ scatter (p ∘ f) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      rw [sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),← dist_eq_norm,← dist_eq_norm]
      exact hc _ _
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr ha.le))) (by positivity))
    (Finset.prod_nonneg fun i _ => hw _)

end Heat

end KneserPoulsenHigherLiftSystems
