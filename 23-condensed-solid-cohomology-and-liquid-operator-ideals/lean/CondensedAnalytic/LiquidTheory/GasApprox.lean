import CondensedAnalytic.LiquidTheory.AtomAssembly

/-! Approximation and nuclear presentations have precisely the same
stretch exponent over arbitrary real Banach spaces. -/
noncomputable section
open Module
namespace CondensedAnalytic.LiquidTheory.Approx
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
open CondensedAnalytic.LiquidTheory.Spectrum Finset Filter
open scoped Topology
variable {T : E →L[ℝ] F} {φ : ℕ → E →L[ℝ] ℝ} {y : ℕ → F}
  {a C b γ p : ℝ}

lemma six (n : ℕ) : ((n : ℝ)+1) / 6 ≤ ((n/6 : ℕ) : ℝ)+1 := by
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 6)]
  exact_mod_cast (show n+1 ≤ (n/6+1)*6 by omega)

theorem stretch_six (hc : 0 ≤ C) (hb : 0 < b) (hg : 0 < γ) (n : ℕ) :
    4 * stretch C b γ (n/6) ≤ stretch (4*C) (b / (6:ℝ)^γ) γ n := by
  unfold stretch
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp, neg_le_neg_iff, div_mul_eq_mul_div, mul_div_assoc,
    ← Real.div_rpow (by positivity) (by norm_num)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (six n) hg.le) hb.le

theorem approx_to_gas [CompleteSpace F] (hc : 0 < C) (hb : 0 < b) (hg : 0 < γ)
    (h : ∀ n, an T n ≤ stretch C b γ n) :
    Expansion T (fun w => Dominated w (stretch (4*C) (b / (6:ℝ)^γ) γ)) :=
  expansion_of_an (stretch_antitone hc.le hb.le hg.le)
    (fun _ => mul_pos hc (Real.exp_pos _)) (stretch_summable hc.le hb hg).tendsto_atTop_zero h
    (stretch_nonneg (by positivity) _ _) (stretch_summable (by positivity) (by positivity) hg)
    (stretch_six hc.le hb hg)

theorem gas_exponent [CompleteSpace F] (hg : 0 < γ) :
    (∃ C b, 0 ≤ C ∧ 0 < b ∧ Expansion T (fun w => Dominated w (stretch C b γ))) ↔
      ∃ C b, 0 ≤ C ∧ 0 < b ∧ Dominated (an T) (stretch C b γ) := by
  constructor
  · rintro ⟨C,b,hc,hb,φ,y,hs,hd⟩
    exact ⟨_,_,tsum_nonneg (stretch_nonneg hc _ _),half_pos hb,
      (dominated_nat_iff (an_anti _)).mpr (gas_to_approx hs hc hb hg hd)⟩
  · rintro ⟨C,b,hc,hb,h⟩
    have he (n : ℕ) : an T n ≤ stretch (C+1) b γ n :=
      ((dominated_nat_iff (an_anti _)).mp h n).trans (by unfold stretch; gcongr; linarith)
    exact ⟨4*(C+1),b / (6:ℝ)^γ,by positivity,by positivity,approx_to_gas (by positivity) hb hg he⟩

theorem gas_iff_an [CompleteSpace F] : GasExpansion T ↔ Gas (an T) := by
  refine ⟨gas_an,?_⟩
  rintro ⟨C,b,γ,hc,hb,hg,h⟩
  obtain ⟨C',b',hc',hb',φ,y,hs,hd⟩ := (gas_exponent (T := T) hg).mpr ⟨C,b,hc,hb,h⟩
  exact ⟨φ,y,hs,C',b',γ,hc',hb',hg,hd⟩

theorem gas_iff_small_moments [CompleteSpace F] :
    GasExpansion T ↔ ∃ γ A, 0 < γ ∧ 0 < A ∧ Growth (an T) A γ :=
  gas_iff_an.trans (gas_iff_growth (an_nonneg T))

theorem gas_implies_liquid (h : GasExpansion T) (ha : 0 < a) : LiquidExpansion T a := by
  obtain ⟨φ,y,hs,hd⟩ := h
  exact ⟨φ,y,hs,hd.liquid (size_nn _ _) ha⟩

end CondensedAnalytic.LiquidTheory.Approx
