import FranklUnionClosedEntropy.FucIndependent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true
set_option maxHeartbeats 850000

namespace FranklUnionClosedEntropy

noncomputable def thirdShape (x : ℝ) : ℝ :=
  (3 - 4 * golden - x) / (1 - x)^3 + 4 * golden / (1 + x)^3

theorem third_falls : FallsOnce thirdShape 0 := by
  intro x y hx hxy hy hxn hyp
  have h₀ : 0 < golden := by linarith [golden_bounds.1]
  have scale (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
      (1 - t)^3 * thirdShape t =
       3 - 4 * golden - t + 4 * golden * ((1 - t) / (1 + t))^3 := by
    unfold thirdShape
    rw [div_pow]
    field_simp [show 1 - t ≠ 0 by linarith]
  have hu := mul_neg_of_pos_of_neg (pow_pos (by linarith : 0 < 1 - x) 3) hxn
  have hv := mul_pos (pow_pos (by linarith : 0 < 1 - y) 3) hyp
  rw [scale x hx (hxy.trans hy)] at hu
  rw [scale y (hx.trans hxy) hy] at hv
  have hw : 4 * golden * ((1 - y)/(1 + y))^3 ≤ 4 * golden * ((1 - x)/(1 + x))^3 := by
    have h : 0 < 1 - y := by linarith
    have hy0 : 0 < y := hx.trans hxy
    gcongr; linarith
  linarith

theorem second_at_golden : 0 < slopeSecond golden := by
  obtain ⟨lo,hi⟩ := golden_bounds
  unfold slopeSecond
  rw [sub_pos, div_lt_div_iff₀ (pow_pos (by linarith) _) (pow_pos (by linarith) _)]
  calc 2 * golden * (1 - golden)^2 ≤ 2 * (619/1000 : ℝ) * (382/1000)^2 := by
          gcongr <;> linarith
       _ < (143/1000 : ℝ) * (1618/1000)^2 := by norm_num
       _ ≤ (2 - 2 * golden - golden) * (1 + golden)^2 := by
          gcongr <;> linarith

theorem second_rises {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < golden)
    (hxp : 0 < slopeSecond x) (hyn : slopeSecond y < 0) : False := by
  have hg : golden < 1 := by linarith [golden_bounds.2]
  have hc : ContinuousOn slopeSecond (Set.Ico 0 1) :=
    fun z hz => (slope_second_deriv z hz.1 hz.2).continuousAt.continuousWithinAt
  obtain ⟨u,hu,du⟩ := exists_hasDerivAt_eq_slope slopeSecond thirdShape hxy
    (hc.mono fun _ hz => ⟨hx.le.trans hz.1,hz.2.trans_lt (hy.trans hg)⟩)
    (fun z hz => slope_second_deriv z (hx.trans hz.1).le (hz.2.trans (hy.trans hg)))
  obtain ⟨v,hv,dv⟩ := exists_hasDerivAt_eq_slope slopeSecond thirdShape hy
    (hc.mono fun _ hz => ⟨(hx.trans hxy).le.trans hz.1,hz.2.trans_lt hg⟩)
    (fun z hz => slope_second_deriv z ((hx.trans hxy).trans hz.1).le (hz.2.trans hg))
  refine third_falls u v (hx.trans hu.1) (hu.2.trans hv.1) (hv.2.trans hg) ?_ ?_
  · rw [du]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  · rw [dv]; exact div_pos (by linarith [second_at_golden]) (by linarith)

theorem first_rises {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < golden)
    (hxp : 0 < slopeFirst x) (hyn : slopeFirst y < 0) : False := by
  have hy1 : y < 1 := by linarith [golden_bounds.2]
  have hc : ContinuousOn slopeFirst (Set.Ico 0 1) :=
    fun z hz => (slope_first_deriv z hz.1 hz.2).continuousAt.continuousWithinAt
  obtain ⟨u,hu,du⟩ := exists_hasDerivAt_eq_slope slopeFirst slopeSecond hx
    (hc.mono fun _ hz => ⟨hz.1,hz.2.trans_lt (hxy.trans hy1)⟩)
    (fun z hz => slope_first_deriv z hz.1.le (hz.2.trans (hxy.trans hy1)))
  obtain ⟨v,hv,dv⟩ := exists_hasDerivAt_eq_slope slopeFirst slopeSecond hxy
    (hc.mono fun _ hz => ⟨hx.le.trans hz.1,hz.2.trans_lt hy1⟩)
    (fun z hz => slope_first_deriv z (hx.trans hz.1).le (hz.2.trans hy1))
  refine second_rises hu.1 (hu.2.trans hv.1) (hv.2.trans hy) ?_ ?_
  · rw [du,show slopeFirst 0 = 0 by simp [slopeFirst]]
    exact div_pos (by linarith) (by linarith)
  · rw [dv]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)

theorem slope_nonpos {x : ℝ} (hx : 0 < x) (hx' : x < golden) :
    slopeNum x ≤ 0 := by
  have hg : golden < 1 := by linarith [golden_bounds.2]
  have hc : ContinuousOn slopeNum (Set.Ico 0 1) :=
    fun z hz => (slope_deriv z hz.1 hz.2).continuousAt.continuousWithinAt
  by_contra! hp
  obtain ⟨u,hu,du⟩ := exists_hasDerivAt_eq_slope slopeNum slopeFirst hx
    (hc.mono fun _ hz => ⟨hz.1,hz.2.trans_lt (hx'.trans hg)⟩)
    (fun z hz => slope_deriv z hz.1.le (hz.2.trans (hx'.trans hg)))
  obtain ⟨v,hv,dv⟩ := exists_hasDerivAt_eq_slope slopeNum slopeFirst hx'
    (hc.mono fun _ hz => ⟨hx.le.trans hz.1,hz.2.trans_lt hg⟩)
    (fun z hz => slope_deriv z (hx.trans hz.1).le (hz.2.trans hg))
  refine first_rises hu.1 (hu.2.trans hv.1) hv.2 ?_ ?_
  · rw [du,show slopeNum 0 = 0 by simp [slopeNum]]
    exact div_pos (by linarith) (by linarith)
  · rw [dv,slope_zero]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)

theorem boppana_ratio {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    entRatio x ≤ golden * entRatio (x ^ 2) := by
  rcases le_or_gt golden x with h|h
  · exact boppana_upper_half h hx'
  have hg : golden < 1 := by linarith [golden_bounds.2]
  have hdec : AntitoneOn ratioGap (Set.Ioc 0 golden) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
    · exact ratioGap_continuous.mono fun _ hz => ⟨hz.1,hz.2.trans hg.le⟩
    · intro z hz
      rw [interior_Ioc] at hz
      exact (ratioGap_deriv hz.1 (hz.2.trans hg)).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Ioc] at hz
      rw [(ratioGap_deriv hz.1 (hz.2.trans hg)).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (slope_nonpos hz.1 hz.2) (pow_nonneg hz.1.le _)
  have ht := hdec ⟨hx,h.le⟩ ⟨hx.trans h,le_rfl⟩ h.le
  rw [ratioGap_at_golden] at ht
  exact sub_nonneg.mp ht

theorem boppana {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    x * binEnt x ≤ golden * binEnt (x ^ 2) := by
  rcases hx.eq_or_lt with h|h
  · rw [← h]; simp [binEnt_zero]
  have ht := boppana_ratio h hx'
  unfold entRatio at ht
  field_simp at ht
  linarith

theorem universal_transfer {n : ℕ} (μ : FinDist (Word n)) {m : ℝ}
    (hm : ∀ i, m ≤ (μ.map (fun x => x i)).p false) :
    m * μ.ent ≤ golden * (unionDist μ).ent := by
  have hgold : 0 ≤ golden := by linarith [golden_bounds.1]
  have hsum_e : ∑ i : Fin n, e_site μ i = μ.ent := by
    have h := FinDist.H_word_chain_rule μ (id : Word n → Word n)
    simpa [e_site, FinDist.H, FinDist.map_id] using h.symm
  have hsum_u := independent_union_chain μ
  rw [← hsum_e, Finset.mul_sum]
  refine le_trans (b := ∑ i, golden * u_site μ i) (Finset.sum_le_sum ?_) ?_
  · intro i _
    let t := (μ.map (fun x => x i)).p false
    have he : 0 ≤ e_site μ i := FinDist.Hcond_nonneg _ _ _
    have hu : 0 ≤ u_site μ i := FinDist.Hcond_nonneg _ _ _
    rcases le_or_gt m 0 with hm0|hm0
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hm0 he) (mul_nonneg hgold hu)
    have ht : 0 < t := hm0.trans_le (hm i)
    rcases he.eq_or_lt with h|hp
    · rw [← h, mul_zero]
      exact mul_nonneg hgold hu
    obtain ⟨q,⟨hq0,hq1⟩,hq⟩ := exists_entRatio_eq (div_pos hp ht)
    have hu' := u_site_ge_sq_entRatio μ i hq0 hq1 ht hq
    calc m * e_site μ i ≤ t * e_site μ i := mul_le_mul_of_nonneg_right (hm i) he
         _ = t ^ 2 * entRatio q := by rw [hq]; field_simp
         _ ≤ t ^ 2 * (golden * entRatio (q ^ 2)) :=
           mul_le_mul_of_nonneg_left (boppana_ratio hq0 hq1.le) (sq_nonneg t)
         _ = golden * (t ^ 2 * entRatio (q ^ 2)) := by ring
         _ ≤ golden * u_site μ i := mul_le_mul_of_nonneg_left hu' hgold
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hsum_u hgold

end FranklUnionClosedEntropy
