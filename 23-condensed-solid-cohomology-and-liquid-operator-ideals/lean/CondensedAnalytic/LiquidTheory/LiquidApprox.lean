import CondensedAnalytic.LiquidTheory.GasApprox

/-! From approximation-number estimates to rank-one series, with an
explicit polynomial majorant and with no approximation property. -/
noncomputable section
open Module
namespace CondensedAnalytic.LiquidTheory.Approx
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
open CondensedAnalytic.LiquidTheory.Spectrum Finset Filter
open scoped Topology
variable {T : E →L[ℝ] F} {φ : ℕ → E →L[ℝ] ℝ} {y : ℕ → F}
  {a C b γ p : ℝ}

lemma poly_anti (hc : 0 ≤ C) (hp : 0 < p) : Antitone (poly C p) := by
  intro n m h
  unfold poly
  gcongr

lemma poly_sum (hc : 0 ≤ C) (hp : 0 < p) (h₁ : p < 1) : Summable (poly C p) := by
  simpa only [Moment,Real.rpow_one] using poly_moment hc hp h₁

lemma poly_rescale (hc : 0 ≤ C) (hp : 0 < p) {d : ℕ} (hd : 0 < d) (n : ℕ) :
    poly C p (n/d) ≤ poly (C * (d : ℝ) ^ p⁻¹) p n := by
  have hm : ((n : ℝ)+1) / d ≤ ((n/d : ℕ) : ℝ)+1 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < d)]
    have hk := Nat.lt_mul_div_succ n hd
    rw [mul_comm] at hk
    exact_mod_cast hk
  unfold poly
  rw [← div_div_eq_mul_div, ← Real.div_rpow (by positivity) (by positivity)]
  gcongr

theorem approx_to_poly [CompleteSpace F] (hc : 0 < C) (hp : 0 < p) (h₁ : p < 1)
    (h : ∀ n, an T n ≤ poly C p n) :
    Expansion T (fun w => Dominated w (poly (4 * (C * (6 : ℝ) ^ p⁻¹)) p)) := by
  refine expansion_of_an (poly_anti hc.le hp) (fun j => by unfold poly; positivity)
    (poly_sum hc.le hp h₁).tendsto_atTop_zero h (poly_nonneg (by positivity) _)
    (poly_sum (by positivity) hp h₁) ?_
  intro n
  refine (mul_le_mul_of_nonneg_left (poly_rescale hc.le hp (show 0 < 6 by decide) n)
    (show (0 : ℝ) ≤ 4 by norm_num)).trans ?_
  unfold poly
  rw [← mul_div_assoc]
  norm_num

theorem liquid_of_an [CompleteSpace F] (ha : a ≤ 1) (h : Liquid (an T) a) :
    LiquidExpansion T a := by
  obtain ⟨p,C,hp,he,hC,h⟩ := (liquid_iff (an_nonneg T)).mp h
  have ht (i : ℕ) : an T i ≤ poly (C+1) p i := by
    refine ((dominated_nat_iff (an_anti _)).mp h i).trans ?_
    unfold poly
    gcongr
    linarith
  obtain ⟨φ,y,hs,hd⟩ := approx_to_poly (by positivity) hp (he.trans_le ha) ht
  exact ⟨φ,y,hs,(liquid_iff (size_nn _ _)).mpr ⟨p,_,hp,he,by positivity,hd⟩⟩

end CondensedAnalytic.LiquidTheory.Approx
