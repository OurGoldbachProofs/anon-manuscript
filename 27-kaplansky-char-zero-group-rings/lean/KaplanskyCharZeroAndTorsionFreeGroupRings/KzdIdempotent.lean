import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdIteration

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

variable {G K : Type*} [Group G] [RCLike K]

theorem traceApprox (e : MonoidAlgebra K G) (h : e*e=e) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hb : ∀ x, t * energy (mirror e * x) ≤ energy x) {δ : ℝ} (p : 0 < δ) :
    ∃ d : ℝ, t * energy e ≤ d ∧ ‖traceG e - (d : K)‖ < δ := by
  have dcy (n : ℕ) : energy (stepG e t ^ n * e) ≤ (1-t)^n * energy e := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
      exact (stepContract e h ht hb _).trans
        (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr ht'))
  have he := energyNonneg e
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show 0 < δ^2 / (energy e + 1) by positivity)
    (show 1-t < 1 by linarith)
  obtain ⟨d,hd,eq⟩ := iterTrace e h ht hb n
  refine ⟨d,hd,?_⟩
  rw [← eq, ((stepComm e h t).pow_right _).eq]
  have le := pow_le_pow_of_le_one (sub_nonneg.mpr ht') (show 1-t ≤ 1 by linarith)
    (show n ≤ 2*n+2 by omega)
  have bd := (energyCoeff _ 1).trans (dcy (2*n+2))
  have hh := mul_le_mul_of_nonneg_right le he
  have ht2 := (lt_div_iff₀ (show 0 < energy e + 1 by linarith)).mp hn
  unfold traceG
  nlinarith [pow_nonneg (sub_nonneg.mpr ht') n]

theorem idempotentPositive {e : MonoidAlgebra K G} (h : e*e=e) (ne : e ≠ 0) :
    0 < RCLike.re (traceG e) ∧ RCLike.im (traceG e) = 0 := by
  obtain ⟨t,ht,ht',hb⟩ := stepExists e
  constructor
  · obtain ⟨d,hd,p⟩ := traceApprox e h ht ht' hb (mul_pos ht (energyPos ne))
    have a := (RCLike.abs_re_le_norm _).trans_lt p
    rw [map_sub, RCLike.ofReal_re, abs_lt] at a
    linarith
  · by_contra ne'
    obtain ⟨d,_,p⟩ := traceApprox e h ht ht' hb (abs_pos.mpr ne')
    have a := (RCLike.abs_im_le_norm _).trans_lt p
    rw [map_sub, RCLike.ofReal_im, sub_zero] at a
    exact lt_irrefl _ a

theorem idempotentTrace {e : MonoidAlgebra K G} (h : e*e=e) (ne : e ≠ 0) (nt : e ≠ 1) :
    0 < RCLike.re (traceG e) ∧ RCLike.re (traceG e) < 1 ∧ RCLike.im (traceG e) = 0 := by
  have hc : (1-e)*(1-e) = 1-e := by
    rw [sub_mul, one_mul, mul_sub, mul_one, h, sub_self, sub_zero]
  have u := (idempotentPositive hc (sub_ne_zero.mpr (Ne.symm nt))).1
  rw [traceSub, traceOne, map_sub, RCLike.one_re] at u
  exact ⟨(idempotentPositive h ne).1, by linarith, (idempotentPositive h ne).2⟩

end KaplanskyCharZeroAndTorsionFreeGroupRings
