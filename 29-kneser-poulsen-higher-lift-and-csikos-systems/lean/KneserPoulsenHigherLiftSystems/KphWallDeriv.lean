import KneserPoulsenHigherLiftSystems.KphWallIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

namespace Nine

theorem sweep_deriv {e s : ℝ} (he : Side e) (hs : -1 < s) {f g : ℝ → ℝ}
    (hd : DPos f g) (hg : Regular g) : HasDerivAt (sweep e f) (sweep e g s) s := by
  have hf : Regular f := fun x hx => (hd _ hx).continuousAt.continuousWithinAt
  let I := Set.Icc (-1:ℝ) (s+1)
  have hi : I ∈ nhds s := Icc_mem_nhds hs (by linarith)
  have hp : Set.MapsTo Prod.fst (region e ×ˢ I) (region e) := fun _ h => h.1
  have base : ContinuousOn (fun y : X × ℝ => room y.1 + y.2) (region e ×ˢ I) :=
    ((room_cont he).comp continuousOn_fst hp).add continuousOn_snd
  have sc : ContinuousOn (fun y : X × ℝ => jac y.1 * g (room y.1 + y.2)) (region e ×ˢ I) :=
    ((jac_cont he).comp continuousOn_fst hp).mul (hg.comp base (fun y h => by
      change 0 < room y.1 + y.2
      linarith only [room_bound he h.1,h.2.1]))
  obtain ⟨C,hC⟩ := ((compact_region he).prod isCompact_Icc).exists_bound_of_continuousOn sc
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C)
    (F := fun u x => jac x * f (room x + u)) (F' := fun u x => jac x * g (room x + u))
    (μ := MeasureTheory.volume.restrict (region e)) hi ?_ (sweep_integrable he hs.le hf)
    (sweep_integrable he hs.le hg).aestronglyMeasurable ?_
    (MeasureTheory.integrableOn_const (compact_region he).measure_lt_top.ne) ?_).2
  · exact Filter.Eventually.mono hi fun u hu => (sweep_integrable he hu.1 hf).aestronglyMeasurable
  · exact (MeasureTheory.ae_restrict_iff' (closed_region e).measurableSet).mpr
      (MeasureTheory.ae_of_all _ fun x hx u hu => hC (x,u) ⟨hx,hu⟩)
  · apply (MeasureTheory.ae_restrict_iff' (closed_region e).measurableSet).mpr
    apply MeasureTheory.ae_of_all
    intro x hx u hu
    have a := (hd (room x + u) (by linarith only [room_bound he hx,hu.1])).comp u
      ((hasDerivAt_id' u).const_add (room x))
    rw [mul_one] at a
    exact a.const_mul (jac x)

def fall (b : ℝ) (n : ℕ) : ℝ :=
  Nat.rec (motive := fun _ => ℝ → ℝ) (fun _ => 1) (fun _ f x => x * f (x-1)) n b

theorem fall_zero (b : ℝ) : fall b 0 = 1 := rfl
theorem fall_succ (b : ℝ) (n : ℕ) : fall b (n+1) = b * fall (b-1) n := rfl

theorem jet_reg (a b : ℝ) : Regular (jet a b) :=
  fun _ hx => (jet_deriv a b _ hx).continuousAt.continuousWithinAt

theorem sweep_nth {e s : ℝ} (he : Side e) (hs : -1 < s) (n : ℕ)
    (a b : ℝ) {F : ℝ → ℝ} (hF : ∀ t, -1 < t → F t = sweep e (jet a b) t) :
    ((deriv : (ℝ → ℝ) → ℝ → ℝ)^[n]) F s =
      sweep e (jet (a*fall b n) (b-n)) s := by
  induction n generalizing F a b with
  | zero => simpa [fall_zero] using hF s hs
  | succ n ih =>
    have eq (t : ℝ) (ht : -1 < t) : deriv F t = sweep e (jet (a*b) (b-1)) t :=
      ((sweep_deriv he ht (jet_deriv a b) (jet_reg _ _)).congr_of_eventuallyEq
        ((lt_mem_nhds ht).mono fun u hu => hF u hu)).deriv
    rw [Function.iterate_succ_apply,ih _ _ eq,fall_succ,mul_assoc,Nat.cast_succ]
    congr 2
    ring

theorem falling_sign (n : ℕ) : fall ((n:ℝ)-1/2) (n+1) < 0 := by
  induction n with
  | zero => norm_num [fall_succ,fall_zero]
  | succ n ih =>
    rw [fall_succ,Nat.cast_succ,show (n:ℝ)+1-1/2-1 = n-1/2 by ring]
    exact mul_neg_of_pos_of_neg (by have := Nat.cast_nonneg (α := ℝ) n; linarith) ih

/-- With 2m added coordinates the exponent is m - 3/2. The m-th derivative is negative. -/
theorem every_order {e s : ℝ} (he : Side e) (hs : -1 < s) (n : ℕ) :
    ((deriv : (ℝ → ℝ) → ℝ → ℝ)^[n+1]) (sweep e (jet 1 (n-1/2))) s < 0 := by
  rw [sweep_nth he hs (n+1) 1 (n-1/2) (fun _ _ => rfl),one_mul]
  apply sweep_neg he hs.le (jet_reg _ _)
  exact fun x hx => mul_neg_of_neg_of_pos (falling_sign n) (Real.rpow_pos_of_pos hx _)

theorem five_raw {e s : ℝ} (he : Side e) (hs : -1 < s) :
    ((deriv : (ℝ → ℝ) → ℝ → ℝ)^[2]) (sweep e (jet 1 1)) s = 0 := by
  rw [sweep_nth he hs 2 1 1 (fun _ _ => rfl)]
  norm_num [fall_succ,fall_zero,sweep,jet]

end Nine

end KneserPoulsenHigherLiftSystems
