import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
namespace TwistCompatibility.Elliptic.JointBound
open Finset

/-- The signed edge estimate uses the norm bound on the sum of two columns. -/
theorem young {c x g : ℝ} (hc : 0 < c) (hx : 0 < x) (hg : |g| ≤ 2) (u v : ℝ) :
    2*g*u*v ≤ c/x*u^2 + (4*x/c)*v^2 := by
  obtain ⟨hm,hp⟩ := abs_le.mp hg
  have hh : 0 ≤ (4-g^2)*x^2*v^2 :=
    mul_nonneg (mul_nonneg (by nlinarith) (sq_nonneg _)) (sq_nonneg _)
  field_simp
  nlinarith only [sq_nonneg (c*u-g*x*v),hh]

def cost (c : ℝ) := max (2 + c/2) (4/c)

theorem layer {c r w : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1) (hw : 0 ≤ w) :
    2*r*w + c*(r/2*w) + (4/c)*((1-r)*w) ≤ cost c*w := by
  have hp := mul_le_mul_of_nonneg_right (le_max_left (2+c/2) (4/c)) (mul_nonneg hr hw)
  have hq := mul_le_mul_of_nonneg_right (le_max_right (2+c/2) (4/c))
    (mul_nonneg (sub_nonneg.mpr hs) hw)
  unfold cost
  linarith

/-- Quadrature weights on edges include the frequency measure. The two budget
hypotheses are the parent translation bound and the child frequency sum. -/
theorem finite_bound {I E : Type} [Fintype I] [Fintype E]
    (r w : I → ℝ) (μ x g u v : E → ℝ) {c center : ℝ}
    (hc : 0 < c) (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, r i ≤ 1) (hw : ∀ i, 0 ≤ w i)
    (hμ : ∀ e, 0 ≤ μ e) (hx : ∀ e, 0 < x e) (hg : ∀ e, |g e| ≤ 2)
    (hC : center ≤ ∑ i, 2*r i*w i)
    (hP : ∑ e, μ e * ((x e)⁻¹ * u e ^ 2) ≤ ∑ i, r i/2*w i)
    (hQ : ∑ e, μ e * (x e * v e ^ 2) ≤ ∑ i, (1-r i)*w i) :
    center + ∑ e, μ e * (2*g e*u e*v e) ≤ cost c * ∑ i, w i := by
  have hE : ∑ e, μ e * (2*g e*u e*v e) ≤
      c * ∑ e, μ e * ((x e)⁻¹ * u e ^ 2) + (4/c) * ∑ e, μ e * (x e * v e ^ 2) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun e _ => (mul_le_mul_of_nonneg_left
      (young hc (hx e) (hg e) (u e) (v e)) (hμ e)).trans_eq ?_
    simp only [div_eq_mul_inv]
    ring
  refine (add_le_add hC (hE.trans (add_le_add (mul_le_mul_of_nonneg_left hP hc.le)
    (mul_le_mul_of_nonneg_left hQ (by positivity))))).trans ?_
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [← add_assoc]; exact layer (hr i) (hs i) (hw i)

def balance := 2 * (Real.sqrt 3 - 1)

theorem sqrt_gt : 1 < Real.sqrt 3 := by
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]

theorem balance_pos : 0 < balance := mul_pos (by norm_num) (sub_pos.mpr sqrt_gt)

theorem optimal : cost balance = 1 + Real.sqrt 3 := by
  have h : 4 / balance = 1 + Real.sqrt 3 := by
    rw [div_eq_iff balance_pos.ne']
    unfold balance
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  rw [cost,h,show 2+balance/2 = 1+Real.sqrt 3 by unfold balance; ring,max_self]

theorem ratio {B G : ℝ} (hG : 0 < G) (h : B ≤ cost balance * G) :
    B/G ≤ 1 + Real.sqrt 3 := (div_le_iff₀ hG).mpr (optimal ▸ h)

theorem threshold {θ : ℝ} (hθ : 0 < 1+4*θ) :
    2*θ/(1+4*θ)*(1+Real.sqrt 3) > 1 ↔ θ > (1+Real.sqrt 3)/4 := by
  rw [div_mul_eq_mul_div,gt_iff_lt,lt_div_iff₀ hθ,gt_iff_lt]
  conv_rhs => rw [← mul_lt_mul_iff_right₀ (sub_pos.mpr sqrt_gt)]
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  constructor <;> intro h <;> nlinarith

theorem necessary {θ b B G : ℝ} (hθ : 0 ≤ θ) (hG : 0 < G) (hb : 0 ≤ b)
    (hband : b ≤ 2*θ/(1+4*θ)) (h : B ≤ cost balance * G) (gain : G < b*B) :
    (1+Real.sqrt 3)/4 < θ := by
  apply (threshold (θ := θ) (by positivity)).mp
  rw [optimal] at h
  apply (mul_lt_mul_iff_left₀ hG).mp
  rw [one_mul,mul_assoc]
  exact gain.trans_le ((mul_le_mul_of_nonneg_left h hb).trans
    (mul_le_mul_of_nonneg_right hband (by positivity)))

theorem least_cost {c : ℝ} (hc : 0 < c) : 1 + Real.sqrt 3 ≤ cost c := by
  rcases le_total balance c with h|h
  · apply le_trans _ (le_max_left _ _)
    unfold balance at h
    linarith
  apply le_trans _ (le_max_right _ _)
  have he : 4 / balance = 1 + Real.sqrt 3 := by
    rw [div_eq_iff balance_pos.ne']
    unfold balance
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  exact he.ge.trans (div_le_div_of_nonneg_left (by norm_num) hc h)

theorem no_gain {θ b B G : ℝ} (hθ : 0 ≤ θ) (hhalf : θ ≤ 1/2)
    (hG : 0 < G) (hb : 0 ≤ b) (hband : b ≤ 2*θ/(1+4*θ))
    (h : B ≤ cost balance * G) : b*B ≤ G := by
  by_contra! gain
  linarith [necessary hθ hG hb hband h gain,sqrt_gt]

end TwistCompatibility.Elliptic.JointBound
