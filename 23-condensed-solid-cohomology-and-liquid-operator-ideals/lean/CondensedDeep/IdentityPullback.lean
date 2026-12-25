import CondensedAnalytic.OperatorIdeals.C3Buckets

/-! Translation averaging pulls back a convolution matrix at the optimal
cardinality factor, with no condition on the distribution of the keys. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

noncomputable section
open Finset
open CondensedAnalytic.OperatorIdeals.C3
namespace CondensedDeep.Pullback
variable {ι K : Type} [Fintype ι] [AddCommGroup K]

def term (f : ι → K) (x y : K → ℝ) (c : K) :=
  ‖fun i => x (f i + c)‖ * ∑ i, |y (f i + c)|

lemma term_nonneg (f : ι → K) (x y : K → ℝ) (c : K) : 0 ≤ term f x y c :=
  mul_nonneg (norm_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)

variable [Fintype K]

lemma term_sum (f : ι → K) (x y : K → ℝ) :
    ∑ c, term f x y c ≤ (Fintype.card ι:ℝ) * (‖x‖ * ∑ a, |y a|) := by
  have hx (c : K) : ‖fun i => x (f i + c)‖ ≤ ‖x‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun _ => norm_le_pi_norm _ _
  have hy (i : ι) : ∑ c, |y (f i + c)| = ∑ a, |y a| :=
    Equiv.sum_comp (Equiv.addLeft (f i)) (fun a => |y a|)
  calc
    _ ≤ ∑ c, ‖x‖ * ∑ i, |y (f i + c)| := sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_right (hx c) (sum_nonneg fun _ _ => abs_nonneg _)
    _ = _ := by
      rw [← mul_sum,sum_comm]
      simp_rw [hy]
      rw [sum_const,card_univ,nsmul_eq_mul,mul_left_comm]

lemma root_sum (f : ι → K) (x y : K → ℝ) :
    ∑ c, Real.sqrt (term f x y c) ≤
      Real.sqrt ((Fintype.card K:ℝ)*Fintype.card ι) *
        Real.sqrt (‖x‖ * ∑ a, |y a|) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : K => (1:ℝ))
    (fun c => Real.sqrt (term f x y c))
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,
    Real.sq_sqrt (term_nonneg _ _ _ _)] at h
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (term_sum f x y) (by positivity))

theorem translate (f : ι → K) (M : K → ℝ) {u : ℝ}
    (h : HalfCost (fun x y => M (x-y)) u) :
    HalfCost (fun i j => M (f i - f j)) (((Fintype.card ι:ℝ)/Fintype.card K) * u) := by
  obtain ⟨τ,ft,x,y,he,hb⟩ := h
  let W (c : K) := ∑ t, Real.sqrt (term f (x t) (y t) c)
  let A := ∑ t, Real.sqrt (‖x t‖ * ∑ i, |y t i|)
  let d : ℝ := Fintype.card K
  let n : ℝ := Fintype.card ι
  have hd : 0 < d := by unfold d; positivity
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hw : ∑ c, W c ≤ Real.sqrt (d*n) * A := by
    unfold W A
    rw [sum_comm,mul_sum]
    exact sum_le_sum fun t _ => root_sum f _ _
  obtain ⟨c,_,hc⟩ := exists_min_image (univ : Finset K) W univ_nonempty
  refine ⟨τ,ft,fun t i => x t (f i+c),fun t i => y t (f i+c),?_,?_⟩
  · intro i j
    simpa only [add_sub_add_right_eq_sub] using he (f i+c) (f j+c)
  have hw' := (sum_le_sum hc).trans hw
  rw [sum_const,card_univ,nsmul_eq_mul] at hw'
  have h₀ : 0 ≤ W c := sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have h₂ := pow_le_pow_left₀ (mul_nonneg hd.le h₀) hw' 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg hd.le hn)] at h₂
  change W c ^ 2 ≤ n/d*u
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
  refine h₂.trans ((mul_le_mul_of_nonneg_left hb (mul_nonneg hd.le hn)).trans_eq ?_)
  field_simp

end CondensedDeep.Pullback
