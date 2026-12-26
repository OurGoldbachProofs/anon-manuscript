import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section

namespace ThetaRay
open Real

def line (v slope b t : ℝ) := v + (t-b)*slope

theorem support (x b t : ℝ) :
    line (exp (b*x)) (x*exp (b*x)) b t ≤ exp (t*x) := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp ((t-b)*x)) (exp_pos (b*x)).le
  rw [← exp_add, show (t-b)*x+b*x=t*x by ring] at h
  unfold line
  linarith only [h]

theorem sumSupport {ι : Type} {x : ι → ℝ} {b t v s y : ℝ}
    (hb : HasSum (fun i => exp (b*x i)) v)
    (hs : HasSum (fun i => x i * exp (b*x i)) s)
    (ht : HasSum (fun i => exp (t*x i)) y) : line v s b t ≤ y :=
  hasSum_le (fun i => support (x i) b t) (hb.add (hs.mul_left (t-b))) ht

theorem chord (x a t b : ℝ) (ha : a ≤ t) (hb : t ≤ b) :
    (b-a)*exp (t*x) ≤ (b-t)*exp (a*x)+(t-a)*exp (b*x) := by
  have h := mul_le_mul_of_nonneg_left (support x t a) (sub_nonneg.mpr hb)
  have k := mul_le_mul_of_nonneg_left (support x t b) (sub_nonneg.mpr ha)
  unfold line at *
  linarith only [h,k]

theorem segment {ι : Type} {x : ι → ℝ} {F : ℝ → ℝ}
    {a b v s c t : ℝ} (h : ∀ u, a ≤ u → u ≤ b → HasSum (fun i => exp (u*x i)) (F u))
    (ha : a ≤ t) (hb : t ≤ b) (l : F a < line v s c a) (r : F b < line v s c b) :
    F t < line v s c t := by
  rcases ha.eq_or_lt with e|e
  · exact e ▸ l
  have p := hasSum_le (fun i => chord (x i) a t b ha hb)
    ((h t ha hb).mul_left (b-a))
    (((h a le_rfl (ha.trans hb)).mul_left (b-t)).add
      ((h b (ha.trans hb) le_rfl).mul_left (t-a)))
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr (ha.trans hb))
  unfold line at *
  linarith only [p,mul_le_mul_of_nonneg_left l.le (sub_nonneg.mpr hb),
    mul_lt_mul_of_pos_left r (sub_pos.mpr e)]

-- The slopes belong to the same exponential sum as the six supports.
theorem cover {ι κ : Type} (x : ι → ℝ) (y : κ → ℝ) (M R : ℝ → ℝ)
    (hm : ∀ t, 1 ≤ t → HasSum (fun i => exp (t*x i)) (M t))
    (hr : ∀ t, 1 ≤ t → HasSum (fun i => exp (t*y i)) (R t))
    (hy : ∀ i, y i ≤ 0)
    (o p q r : ℝ)
    (ho : HasSum (fun i => x i*exp (1.52*x i)) o)
    (hp : HasSum (fun i => x i*exp (1.61*x i)) p)
    (hq : HasSum (fun i => x i*exp (1.90*x i)) q)
    (hs : HasSum (fun i => x i*exp (2.18*x i)) r)
    (hl : R 1.50 < line (M 1.52) o 1.52 1.50)
    (hu : R 1.55 < line (M 1.52) o 1.52 1.55)
    (h1 : R 1.55 < line (M 1.61) p 1.61 1.55)
    (h2 : R 1.75 < line (M 1.61) p 1.61 1.75)
    (h3 : R 1.75 < line (M 1.90) q 1.90 1.75)
    (h4 : R 2.18 < line (M 1.90) q 1.90 2.18)
    (h5 : 0 ≤ r) (t : ℝ) (ht : 1.50 ≤ t) : R t < M t := by
  have ht' : 1 ≤ t := by linarith
  rcases le_total t 1.55 with k0|ht0
  · exact lt_of_lt_of_le (segment (fun u hu0 _ => hr u (by linarith)) ht k0 hl hu)
      (sumSupport (hm _ (by norm_num)) ho (hm _ ht'))
  rcases le_total t 1.75 with h|h
  · exact lt_of_lt_of_le (segment (fun u hu _ => hr u (by linarith)) ht0 h h1 h2)
      (sumSupport (hm _ (by norm_num)) hp (hm _ ht'))
  rcases le_total t 2.18 with k|k
  · exact lt_of_lt_of_le (segment (fun u hu _ => hr u (by linarith)) h k h3 h4)
      (sumSupport (hm _ (by norm_num)) hq (hm _ ht'))
  have rle : R t ≤ R 2.18 := hasSum_le
    (fun i => exp_monotone (mul_le_mul_of_nonpos_right k (hy i))) (hr _ ht') (hr _ (by norm_num))
  have h0 := sumSupport (hm _ (by norm_num)) hq (hm 2.18 (by norm_num))
  have h6 := sumSupport (hm _ (by norm_num)) hs (hm _ ht')
  exact lt_of_le_of_lt rle (lt_of_lt_of_le (lt_of_lt_of_le h4 h0)
    (le_trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr k) h5)) h6))

theorem powerMinorant {x X Y s : ℝ} (hx : 0 < x) (hX : 0 < X) (hY : X ≤ Y)
    (hs : 0 ≤ s) : exp (s/X*(X-x)) ≤ (Y/x)^s := by
  have h := log_le_sub_one_of_pos (div_pos hx hX)
  rw [log_div hx.ne' hX.ne'] at h
  have u : s/X*(X-x) = (1-x/X)*s := by field_simp
  rw [u,rpow_def_of_pos (div_pos (hX.trans_le hY) hx),log_div (hX.trans_le hY).ne' hx.ne']
  exact exp_monotone (mul_le_mul_of_nonneg_right
    (by linarith only [h,Real.log_le_log hX hY]) hs)

theorem transferDual {L : Type} (dual : L → L) (E : L → ℝ → ℝ)
    (inv : Function.Involutive dual) (R M : L) (t c : ℝ) (hc : 0 < c)
    (hp : ∀ A, E A t = c*E (dual A) t⁻¹)
    (win : E R t⁻¹ ≤ E (dual M) t⁻¹)
    (eqv : L → L → Prop) (hd : eqv (dual M) R → eqv M (dual R))
    (he : E (dual M) t⁻¹ = E R t⁻¹ → eqv (dual M) R) :
    E (dual R) t ≤ E M t ∧ (E M t = E (dual R) t → eqv M (dual R)) := by
  rw [hp,hp M,inv R]
  exact ⟨mul_le_mul_of_nonneg_left win hc.le,fun h => hd (he (mul_left_cancel₀ hc.ne' h))⟩
end ThetaRay

#print axioms ThetaRay.support
#print axioms ThetaRay.sumSupport
#print axioms ThetaRay.chord
#print axioms ThetaRay.segment
#print axioms ThetaRay.cover
#print axioms ThetaRay.powerMinorant
#print axioms ThetaRay.transferDual
