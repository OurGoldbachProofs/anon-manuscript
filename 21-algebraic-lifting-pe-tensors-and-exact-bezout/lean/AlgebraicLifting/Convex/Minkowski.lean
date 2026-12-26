import AlgebraicLifting.Convex.FirstInequality

/-! Optimal constants for the factorial polarization and its normalized form. -/
set_option Elab.async false
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace AlgebraicLifting.Convex
open MeasureTheory Filter Topology Finset MixedVolume
open scoped Pointwise
variable {ι : Type} [Fintype ι]

open Function
variable [DecidableEq ι] [Nonempty ι] {P Q : Set (ι → ℝ)}

theorem minkowski_first (p : Body P) (q : Body Q) :
    let m := Fintype.card ι
    (m.factorial:ℝ) * volume.real P ^ (((m:ℝ)-1)/m) * volume.real Q ^ (1/(m:ℝ)) ≤
      mixedCoeff P Q 1 := by
  let m := Fintype.card ι
  have he : ((m:ℝ)-1)/m = (m:ℝ)⁻¹ * ((m-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (show 1 ≤ m from Fintype.card_pos),Nat.cast_one,div_eq_inv_mul]
  change (m.factorial:ℝ) * volume.real P ^ (((m:ℝ)-1)/m) * volume.real Q ^ (1/(m:ℝ)) ≤ _
  rw [he,Real.rpow_mul_natCast measureReal_nonneg,one_div,mul_right_comm]
  exact minkowski_first_root p q

theorem minkowski_power (p : Body P) (q : Body Q) :
    let m := Fintype.card ι
    volume.real P ^ (m-1) * volume.real Q ≤
      (mixedCoeff P Q 1 / (m.factorial:ℝ))^m := by
  let m := Fintype.card ι
  let x := volume.real P ^ (m:ℝ)⁻¹
  let y := volume.real Q ^ (m:ℝ)⁻¹
  have h : y * x^(m-1) ≤ mixedCoeff P Q 1 / (m.factorial:ℝ) := by
    rw [le_div_iff₀' (by positivity),← mul_assoc]
    exact minkowski_first_root p q
  have hx : x^m = volume.real P := Real.rpow_inv_natCast_pow measureReal_nonneg Fintype.card_ne_zero
  have hy : y^m = volume.real Q := Real.rpow_inv_natCast_pow measureReal_nonneg Fintype.card_ne_zero
  have hh := pow_le_pow_left₀ (by unfold x y; positivity) h m
  rw [mul_pow,hy,pow_right_comm,hx,mul_comm] at hh
  exact hh

theorem coeff_sum (p : Body P) (q : Body Q) {t : ℝ} (ht : 0 ≤ t) :
    mixedCoeff P (P + t • Q) 1 =
      (Fintype.card ι).factorial * volume.real P + t * mixedCoeff P Q 1 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  rw [coeff_one _ _ i,coeff_one _ _ i,mixed_add (fun _ => p) i p (q.smul _),
    mixed_smul (fun _ => p) i q ht,update_eq_self,mixedVolume_unmixed P p.convex p.ne]

/-- The right tangent at the first body supports the entire volume-root curve. -/
theorem tangent (p : Body P) (q : Body Q) (hp : 0 < volume.real P) {t : ℝ} (ht : 0 ≤ t) :
    let m := Fintype.card ι
    let x := volume.real P ^ (m:ℝ)⁻¹
    let d := mixedCoeff P Q 1 / ((m.factorial:ℝ) * x^(m-1))
    volume.real (P + t • Q) ^ (m:ℝ)⁻¹ ≤ x + t*d := by
  let m := Fintype.card ι
  let x := volume.real P ^ (m:ℝ)⁻¹
  have hx : 0 < x := Real.rpow_pos_of_pos hp _
  have he : x^m = volume.real P := Real.rpow_inv_natCast_pow hp.le Fintype.card_ne_zero
  have hm : 1 ≤ m := Fintype.card_pos
  have h := minkowski_first_root p (p.add (q.smul t))
  dsimp only at h ⊢
  rw [coeff_sum p q ht,mul_right_comm] at h
  apply le_of_mul_le_mul_left _ (show 0 < (m.factorial:ℝ)*x^(m-1) by positivity)
  refine h.trans_eq ?_
  rw [mul_add, mul_assoc _ (x^(m-1)) x,← pow_succ, Nat.sub_add_cancel hm,he,
    mul_left_comm _ t, mul_div_cancel₀ _ (by positivity)]

theorem minkowski_second (p : Body P) (q : Body Q) (hm : 2 ≤ Fintype.card ι) :
    (Fintype.card ι).factorial * volume.real P * mixedCoeff P Q 2 ≤
      mixedCoeff P Q 1 ^ 2 := by
  rcases (measureReal_nonneg (μ := volume) (s := P)).eq_or_lt with hp|hp
  · rw [← hp,mul_zero,zero_mul]; exact sq_nonneg _
  let m := Fintype.card ι
  let x := volume.real P ^ (m:ℝ)⁻¹
  have hx : 0 < x := Real.rpow_pos_of_pos hp _
  have he : x^m = volume.real P := Real.rpow_inv_natCast_pow hp.le Fintype.card_ne_zero
  let d := mixedCoeff P Q 1 / ((m.factorial:ℝ) * x^(m-1))
  have hd : mixedCoeff P Q 1 = (m.factorial:ℝ) * d * x^(m-1) := by
    rw [mul_right_comm]; exact (mul_div_cancel₀ _ (by positivity)).symm
  have hc : mixedCoeff P Q 2 ≤ powerCoeff m x d 2 := by
    apply compare_coeff hm
    · intro t ht
      rw [power_expand,← volume_polynomial p q ht.le]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have H := pow_le_pow_left₀ (Real.rpow_nonneg measureReal_nonneg _)
        (tangent p q hp ht.le) m
      rwa [Real.rpow_inv_natCast_pow measureReal_nonneg (show m ≠ 0 from Fintype.card_ne_zero)] at H
    intro j hj
    interval_cases j
    · rw [coeff_zero p,powerCoeff,pow_zero,mul_one,Nat.sub_zero,he]
    rw [powerCoeff,pow_one]; exact hd
  refine (mul_le_mul_of_nonneg_left hc (by positivity :
    0 ≤ (m.factorial:ℝ)*volume.real P)).trans_eq ?_
  have hpow : x^m * x^(m-2) = (x^(m-1))^2 := by
    rw [← pow_add,← pow_mul,show m+(m-2)=(m-1)*2 by unfold m; omega]
  rw [powerCoeff,hd,← he]
  linear_combination ((m.factorial:ℝ)^2*d^2) * hpow

end AlgebraicLifting.Convex
