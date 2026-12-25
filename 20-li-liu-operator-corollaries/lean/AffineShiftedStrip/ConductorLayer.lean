import AffineShiftedStrip.LayerScale
import AffineShiftedStrip.VaughanAndExponents

namespace AffineShiftedStrip
noncomputable section
set_option maxHeartbeats 900000

/-- The large-sieve and Weil estimates for a conductor layer, before the
square root. The scale relations allow real j and both signs of n−2d. -/
theorem conductorLayer (q d j n z t : ℝ) (hq : 1 < q) (hd : 1 ≤ d)
    (hn : n ≤ 3*d) (ht : 0 ≤ t) (hj : q^j = d^t) (hz : q^(n-2*d) = d^z) :
    min (d^2*q^(-j)) (n*(q^(-j)+q^(n-2*d+j))) ≤
      6*d^(2*beta z) := by
  have hq' : 0 < q := by linarith
  have hd' : 0 < d := by linarith
  have hopt := (sieveOptimization z).2 (show layerExponent z t ∈
    layerExponent z '' Set.Ici 0 from ⟨t,ht,rfl⟩)
  have hu : q^(-j) = d^(-t) := by rw [Real.rpow_neg hq'.le,hj,Real.rpow_neg hd'.le]
  have hv : q^(n-2*d+j) = d^z*d^t := by rw [Real.rpow_add hq',hz,hj]
  unfold layerExponent at hopt
  rcases le_total (2-t) (max (1-t) (1+z+t)) with h|h
  · rw [min_eq_left h] at hopt
    refine (min_le_left _ _).trans ?_
    rw [hu,← Real.rpow_natCast d 2,← Real.rpow_add hd',Nat.cast_ofNat,← sub_eq_add_neg]
    exact (Real.rpow_le_rpow_of_exponent_le hd hopt).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  rw [min_eq_right h] at hopt
  have h1 := Real.rpow_le_rpow_of_exponent_le hd (le_trans (le_max_left _ _) hopt)
  have h2 := Real.rpow_le_rpow_of_exponent_le hd (le_trans (le_max_right _ _) hopt)
  rw [sub_eq_add_neg,Real.rpow_add hd',Real.rpow_one] at h1
  rw [Real.rpow_add hd',Real.rpow_add hd',Real.rpow_one] at h2
  refine (min_le_right _ _).trans ?_
  rw [hu,hv]
  linarith only [h1,h2,mul_le_mul_of_nonneg_right hn (show 0 ≤ d^(-t)+d^z*d^t by positivity)]

theorem conductorLog (q d j n : ℝ) (hq : 1 < q) (hd : 1 < d)
    (hn : n ≤ 3*d) (hj : 0 ≤ j) :
    min (d^2*q^(-j)) (n*(q^(-j)+q^(n-2*d+j))) ≤
      6*d^(2*beta ((n-2*d)/Real.logb q d)) := by
  have hq' : 0 < q := by linarith
  have hp := Real.logb_pos hq hd
  have he (a : ℝ) : q^a = d^(a/Real.logb q d) := by
    have e := Real.rpow_logb hq' hq.ne' (by linarith : 0 < d)
    calc
      _ = q^(Real.logb q d * (a/Real.logb q d)) := by rw [mul_div_cancel₀ _ hp.ne']
      _ = _ := by rw [Real.rpow_mul hq'.le,e]
  exact conductorLayer q d j n _ (j/Real.logb q d) hq hd.le hn (div_nonneg hj hp.le) (he _) (he _)

/-- Actual primitive layers. The second branch is unconditional. Only the
pointwise estimate enters here as a hypothesis. -/
theorem conductorPrimitive {K : Type*} [Field K] [Fintype K] (k n j : ℕ)
    (hd : 1 < k+j) (hn : n ≤ 3*(k+j))
    (weil : ∀ g : Singular.Monics K k, ∀ χ : MulChar (AdjoinRoot g.val) ℂ,
      Sieve.Primitive χ → ‖PrimeLayers.S n χ‖ ^ 2 ≤ ((k:ℝ)+j)^2 * (Fintype.card K:ℝ)^n) :
    Sieve.scaled K k n j ≤ 6*((k:ℝ)+j)^(2*beta (((n:ℝ)-2*(k+j))/Real.logb (Fintype.card K) (k+j))) :=
  (Sieve.two_branches k n j weil).trans
    (conductorLog _ _ _ _ (by exact_mod_cast (Fintype.one_lt_card (α := K)))
      (by exact_mod_cast hd) (by exact_mod_cast hn) (by positivity))

end
end AffineShiftedStrip
