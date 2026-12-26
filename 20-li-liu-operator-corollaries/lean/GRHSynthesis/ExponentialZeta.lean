module

public import GRHSynthesis.Boundary

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesis.Boundary
noncomputable section
open Complex Filter HurwitzZeta
open scoped Topology

theorem positive_real {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) : 0 < (1-z).re := by
  have h := Complex.re_le_norm z
  have he := Complex.normSq_eq_norm_sq z
  rw [Complex.normSq_apply,hz] at he
  rw [sub_re,one_re,sub_pos]
  refine lt_of_le_of_ne (h.trans hz.le) fun e => hne ?_
  rw [e] at he
  exact Complex.ext e (by rw [one_im]; nlinarith)

set_option maxHeartbeats 800000 in
theorem radial {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    ∑' n, diff z 1 n = (z-1)*(-log (1-z))+z := by
  have hr : Tendsto (fun r : ℝ => (r:ℂ)*z) (𝓝[<] 1) (𝓝 z) := by
    simpa using ((Complex.continuous_ofReal.tendsto 1).mul_const z).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio 1))
  have hlt : ∀ᶠ r : ℝ in 𝓝[<] 1, ‖(r:ℂ)*z‖ < 1 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r hr' hp
    rw [norm_mul, hz, mul_one, norm_real,Real.norm_eq_abs,abs_of_pos hp]
    exact hr'
  have hl := (differentiableAt_log (mem_slitPlane_iff.mpr
    (Or.inl (positive_real hz hne)))).continuousAt.tendsto.comp (hr.const_sub 1)
  have hd := boundary hr (tendsto_const_nhds (x := (1:ℝ)))
    (hlt.mono fun _ h => ⟨h.le,le_rfl,by norm_num⟩)
  refine tendsto_nhds_unique hd ((((hr.sub_const 1).mul hl.neg).add hr).congr' ?_)
  filter_upwards [hlt] with r h
  symm
  exact transfer (by simpa only [Function.comp_apply,ofReal_one,cpow_one,Nat.cast_add,Nat.cast_one] using
    hasSum_taylorSeries_neg_log' h)

variable {q : ℕ} [NeZero q]

theorem phase (j : ZMod q) :
    ZMod.stdAddChar j = exp (2 * (Real.pi:ℂ) * I * ((j.val / (q:ℝ) : ℝ) : ℂ)) := by
  have h := ZMod.stdAddChar_coe (N := q) (j.val:ℤ)
  rw [Int.cast_natCast,ZMod.natCast_zmod_val, Int.cast_natCast] at h
  rw [h,ofReal_div,ofReal_natCast,ofReal_natCast,mul_div_assoc]

theorem unit_norm (j : ZMod q) : ‖ZMod.stdAddChar j‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

theorem nontrivial {j : ZMod q} (hj : j ≠ 0) : ZMod.stdAddChar j ≠ 1 :=
  mt ((ZMod.isPrimitive_stdAddChar q).zmod_char_eq_one_iff q j).mp hj

/-- At one, take the real Dirichlet exponent down to 1 and the radial
parameter up to 1 in the same absolutely convergent difference series. -/
theorem exponential_zeta_one (j : ZMod q) (hj : j ≠ 0) :
    expZeta (ZMod.toAddCircle j) 1 = -log (1 - ZMod.stdAddChar j) := by
  let z := ZMod.stdAddChar j
  let a := ZMod.toAddCircle j
  have hz : ‖z‖ = 1 := unit_norm j
  have hn : z ≠ 1 := nontrivial hj
  have hc : Tendsto Complex.ofReal (𝓝[>] (1:ℝ)) (𝓝 (1:ℂ)) := by
    simpa using (Complex.continuous_ofReal.tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 1))
  have he := (differentiableAt_expZeta a 1
    (Or.inr (mt ZMod.toAddCircle_eq_zero.mp hj))).continuousAt.tendsto.comp hc
  have ht := boundary (tendsto_const_nhds (x := z))
    (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (1:ℝ)) (𝓝 1))
    (by filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
          (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))] with x hx hu
        exact ⟨hz.le,le_of_lt hx,le_of_lt hu⟩)
  rw [radial hz hn] at ht
  apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
  apply add_right_cancel (b := z)
  refine tendsto_nhds_unique (((he.const_mul (z-1)).add_const z).congr' ?_) ht
  filter_upwards [self_mem_nhdsWithin] with x hx
  symm
  refine transfer ?_
  have hx' : 1 < (x:ℂ).re := hx
  unfold a
  rw [ZMod.toAddCircle_apply]
  apply (hasSum_nat_add_iff 1 (f := fun n : ℕ => z^n / (n:ℂ)^(x:ℂ))).mpr
  rw [Finset.sum_range_one,Nat.cast_zero,Complex.zero_cpow (by
    intro e; rw [e] at hx'; norm_num at hx'),div_zero,add_zero]
  refine (hasSum_expZeta_of_one_lt_re _ hx').congr_fun fun n => ?_
  unfold z
  rw [phase,← exp_nat_mul,mul_comm (n:ℂ)]

end
end GRHSynthesis.Boundary
