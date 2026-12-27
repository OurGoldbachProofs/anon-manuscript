import Mathlib
import DiagonalRamseyBookDescent.DrbWallCompact

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

noncomputable def wallCut (d : ℝ) : ℝ := 1 - Real.exp (-d)

noncomputable def wallValue (F D : ℝ → ℝ) : WallProfile :=
  fun p s => if 0 < s ∧ s ≤ 1 ∧ p ≤ wallCut (D s) then ENNReal.ofReal (F s) else 0

def wallSupport (F D : ℝ → ℝ) : Prop :=
  ContinuousOn F (Set.Icc 0 1) ∧
  ∀ x y, 0 < x → x ≤ y → y ≤ 1 → F y ≤ F x + D x * (y - x)

def wallTerminal (f F D : ℝ → ℝ) : Prop :=
  ∀ s t p w μ A B, 0 < t → t ≤ s → s ≤ 1 → p ≤ wallCut (D s) →
    wallAdmissible f p w μ A B →
    F s + w * F t ≤ A + s * B + w * t * (-Real.log μ)

theorem wallSteep {q d v : ℝ} (hq : q < 1) (hc : wallCut v < q)
    (hd : -Real.log (1 - q) < d) : v < d := by
  unfold wallCut at hc
  have h := Real.log_lt_log (show 0 < 1 - q by linarith)
    (show 1 - q < Real.exp (-v) by linarith)
  rw [Real.log_exp] at h
  linarith

theorem wallCellCrossing {F D : ℝ → ℝ} (hs : wallSupport F D)
    {a b h q d : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) (hq : q < 1)
    (hd : -Real.log (1 - q) < d)
    (calls : ∀ t ∈ Set.Icc a b, wallValue F D q t < ENNReal.ofReal (wallLine a h d t))
    (hbelow : wallLine a h d b < F b) : h < F a := by
  by_contra! hle
  let Δ := fun x => wallLine a h d x - F x
  have hc : ContinuousOn Δ (Set.Icc a b) := by
    have hline : Continuous (wallLine a h d) := by unfold wallLine; fun_prop
    exact hline.continuousOn.sub (hs.1.mono (Set.Icc_subset_Icc ha.le hb))
  have h0 : 0 ∈ Set.Icc (Δ b) (Δ a) :=
    ⟨sub_nonpos.mpr hbelow.le, by simpa [Δ, wallLine] using hle⟩
  obtain ⟨x, hx, hΔ⟩ := intermediate_value_Icc' hab.le hc h0
  have heq : wallLine a h d x = F x := sub_eq_zero.mp hΔ
  have hx0 := ha.trans_le hx.1
  have hx1 := hx.2.trans hb
  have hcut : wallCut (D x) < q := by
    by_contra! hq'
    have h := calls x hx
    rw [wallValue, ite_eq_left ⟨hx0, hx1, hq'⟩, heq] at h
    exact (lt_irrefl _ h)
  have hmul := mul_le_mul_of_nonneg_right (wallSteep hq hcut hd).le (sub_nonneg.mpr hx.2)
  have hf := hs.2 x b hx0 hx.2 hb
  unfold wallLine at heq hbelow
  linarith only [heq, hbelow, hf, hmul]

theorem wallPathCrossing {F D : ℝ → ℝ} (hs : wallSupport F D)
    {θ h s H : ℝ} (r : WallPath (wallValue F D) θ h s H)
    (hs1 : s ≤ 1) (hbelow : H < F s) : h < F θ := by
  induction r with
  | start => exact hbelow
  | step prev hab _ hq hd calls ih =>
    obtain ⟨hp, hle, _⟩ := wallPathLimits prev
    exact ih (hab.le.trans hs1)
      (wallCellCrossing hs (hp.trans_le hle) hab hs1 hq hd calls hbelow)

theorem wallPreserved {f F D : ℝ → ℝ} (hs : wallSupport F D)
    (ht : wallTerminal f F D) :
    wallValue F D ≤ wallOperator f (wallValue F D) := by
  intro p s
  apply le_of_not_gt
  intro h
  obtain ⟨z, ⟨hs0, hz, w, μ, A, B, hc⟩, hl⟩ := wallOperatorBelow.mp h
  unfold wallValue at hl
  split at hl
  next hcond =>
    obtain ⟨_, hs1, hcut⟩ := hcond
    have hzF : z < F s := by
      have hpos : 0 < F s := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hl)
      exact (ENNReal.ofReal_lt_ofReal_iff hpos).mp hl
    rcases hc with ⟨adm, cost⟩ | ⟨π, θ, a, b, hπ, _, adm, r, hb, cost⟩
    · have hw := adm.2.2.1
      have he := ht s s p w μ A B hs0 le_rfl hs1 hcut adm
      linarith only [cost, he, hzF, mul_lt_mul_of_pos_left hzF hw]
    · have hw := adm.2.2.1
      obtain ⟨hθ, hθs, _⟩ := wallPathLimits r
      have hlow := wallPathCrossing hs r hs1 (hb.trans hzF)
      have he := ht s θ π w μ A B hθ hθs hs1 (hπ.le.trans hcut) adm
      linarith only [cost, he, hzF, mul_lt_mul_of_pos_left hlow hw]
  next => exact (not_lt_of_ge bot_le) hl

theorem wallComparison {f F D : ℝ → ℝ} (hs : wallSupport F D)
    (ht : wallTerminal f F D) {p s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hp : p ≤ wallCut (D s)) :
    ENNReal.ofReal (F s) ≤ (wallOperator f).gfp p s := by
  have h := (wallOperator f).le_gfp (wallPreserved hs ht) p s
  rw [wallValue, ite_eq_left ⟨hs0, hs1, hp⟩] at h
  exact h

theorem wallDiagonalComparison {f F D : ℝ → ℝ} (hs : wallSupport F D)
    (ht : wallTerminal f F D) (hd : Real.log 2 ≤ D 1) :
    ENNReal.ofReal (F 1) ≤ ⨅ n, wallDepth f n (1/2) 1 := by
  have hp : (1/2 : ℝ) ≤ wallCut (D 1) := by
    have h := Real.exp_le_exp.mpr (neg_le_neg hd)
    rw [Real.exp_neg (Real.log 2), Real.exp_log (by norm_num : (0:ℝ) < 2)] at h
    unfold wallCut
    linarith
  change ENNReal.ofReal (F 1) ≤ wallLimit f (1/2) 1
  rw [wallGreatestFixedPoint]
  exact wallComparison hs ht (by norm_num) le_rfl hp

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.wallSteep
#print axioms DiagonalRamseyBookDescent.wallCellCrossing
#print axioms DiagonalRamseyBookDescent.wallPathCrossing
#print axioms DiagonalRamseyBookDescent.wallPreserved
#print axioms DiagonalRamseyBookDescent.wallComparison
#print axioms DiagonalRamseyBookDescent.wallDiagonalComparison
