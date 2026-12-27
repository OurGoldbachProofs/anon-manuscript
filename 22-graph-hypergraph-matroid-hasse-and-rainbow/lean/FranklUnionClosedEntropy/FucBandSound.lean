/-
Adapted from Jing Qian's single-stage posterior resampling proof.
Copyright (c) 2026 Jing Qian. Released under the MIT license in LICENSE.
See the accompanying report for changes to the parameters and certificates.
-/
import FranklUnionClosedEntropy.FucBandVerify

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true
set_option maxHeartbeats 1600000

namespace FranklUnionClosedEntropy

theorem band_sound (B : BandData)
    (hK : 2 ≤ B.K) (_hV : 1 ≤ B.V)
    (h0 : B.node 0 = 0) (h1 : B.node (B.K - 1) = G_SCALE)
    (hnodes : ∀ k : ℕ, k < B.K → checkNode B k = true)
    (hintervals : ∀ j : ℕ, j + 1 < B.K → checkInterval B j = true)
    (hverts : ∀ v : ℕ, v < B.V → checkVertPos B v = true)
    (hvpairs : ∀ j k : ℕ, j < B.V → k ≤ j → ∃ wit, checkVPair (B.vert j) (B.vert k) wit = true)
    (hnpairs : ∀ i j : ℕ, i ≤ j → j < B.K → checkNodePair B i j = true)
    {n : ℕ} (μ : FinDist (Word n)) (coord : Fin n)
    (hm : (6088 : ℝ) / 10000 ≤ (μ.map (fun x => x coord)).p false)
    (he_lo : (B.loNum : ℝ) / 1000 ≤ e_site μ coord)
    (he_hi : e_site μ coord ≤ (B.hiNum : ℝ) / 1000) : (1 : ℝ) / 20000 * e_site μ coord ≤ S_site μ coord := by
  have hG_pos : (0 : ℝ) < (G_SCALE : ℝ) := by norm_num [G_SCALE]
  have hU_pos : (0 : ℝ) < (UNIT : ℝ) := by norm_num [UNIT]
  have hM_pos : (0 : ℝ) < (M_SCALE : ℝ) := by norm_num [M_SCALE]
  have hP_pos : (0 : ℝ) < (P_SCALE : ℝ) := by norm_num [P_SCALE]
  have hGU_pos : (0 : ℝ) < (G_SCALE : ℝ) * (UNIT : ℝ) := mul_pos hG_pos hU_pos
  have hnode_prop : ∀ k : ℕ, k < B.K → B.node k ≤ G_SCALE ∧ 0 ≤ B.err k ∧ B.eLo k ≤ hbLo (B.node k) G_SCALE ∧
      hbHi (B.node k) G_SCALE ≤ B.eHi k := by
    intro k hk; simpa only [checkNode, decide_eq_true_eq] using hnodes k hk
  have heLo_le : ∀ k : Fin B.K,
      (B.eLo k.val : ℝ) / ((G_SCALE : ℝ) * (UNIT : ℝ)) ≤ binEnt ((B.node k.val : ℝ) / (G_SCALE : ℝ)) := by
    intro k
    have hp := hnode_prop k.val k.isLt
    have h1 := hbLo_le_binEnt (x := B.node k.val) (n := G_SCALE) (by norm_num [G_SCALE]) hp.1
    have h2 : (B.eLo k.val : ℝ) ≤ (hbLo (B.node k.val) G_SCALE : ℝ) := by exact_mod_cast hp.2.2.1
    have h3 : (B.eLo k.val : ℝ) / ((G_SCALE : ℝ) * (UNIT : ℝ)) ≤
        (hbLo (B.node k.val) G_SCALE : ℝ) / ((G_SCALE : ℝ) * (UNIT : ℝ)) :=
      div_le_div_of_nonneg_right h2 hGU_pos.le
    exact h3.trans (by simpa [Nat.cast_mul] using h1)
  have heHi_ge : ∀ k : Fin B.K,
      binEnt ((B.node k.val : ℝ) / (G_SCALE : ℝ)) ≤ (B.eHi k.val : ℝ) / ((G_SCALE : ℝ) * (UNIT : ℝ)) := by
    intro k
    have hp := hnode_prop k.val k.isLt
    have h1 := binEnt_le_hbHi (x := B.node k.val) (n := G_SCALE) (by norm_num [G_SCALE]) hp.1
    have h2 : (hbHi (B.node k.val) G_SCALE : ℝ) ≤ (B.eHi k.val : ℝ) := by exact_mod_cast hp.2.2.2
    have h3 : (hbHi (B.node k.val) G_SCALE : ℝ) / ((G_SCALE : ℝ) * (UNIT : ℝ)) ≤
        (B.eHi k.val : ℝ) / ((G_SCALE : ℝ) * (UNIT : ℝ)) :=
      div_le_div_of_nonneg_right h2 hGU_pos.le
    exact le_trans (by simpa [Nat.cast_mul] using h1) h3
  let Grid : GridSpec B.K :=
    { hK := hK
      nodes := fun k => (B.node k.val : ℝ) / (G_SCALE : ℝ)
      err := fun k => (B.err k.val : ℝ) / ((G_SCALE : ℝ) * (UNIT : ℝ))
      h0 := by simp [h0]
      h1 := by simp [h1, div_self hG_pos.ne']
      hmono := fun j hj => by
        have hi := hintervals j hj
        have hcond : B.node j < B.node (j + 1) ∧ 0 < B.tmid j ∧ B.tmid j < M_SCALE := by
          by_contra h; simp [checkInterval, h] at hi
        exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hcond.1) hG_pos
      herr_nn := fun k => div_nonneg (by exact_mod_cast (hnode_prop k.val k.isLt).2.1) hGU_pos.le
      herr_gap := fun j hj => by
        have hi := hintervals j hj
        have hcond : B.node j < B.node (j + 1) ∧ 0 < B.tmid j ∧ B.tmid j < M_SCALE := by
          by_contra h; simp [checkInterval, h] at hi
        simp [checkInterval, hcond] at hi
        rcases hcond with ⟨_, ht0, htM⟩
        let tR : ℝ := (B.tmid j : ℝ) / (M_SCALE : ℝ)
        have htR0 : 0 < tR := div_pos (Nat.cast_pos.mpr ht0) hM_pos
        have htR1 : tR < 1 := (div_lt_one hM_pos).mpr (Nat.cast_lt.mpr htM)
        have hlog1 : (quicklogLo (B.tmid j) M_SCALE : ℝ) / (UNIT : ℝ) ≤ Real.log tR :=
          quicklogLo_le_log ht0 (by norm_num [M_SCALE])
        have hlog2 : (quicklogLo (M_SCALE - B.tmid j) M_SCALE : ℝ) / (UNIT : ℝ) ≤ Real.log (1 - tR) := by
          have hsub_pos : 0 < M_SCALE - B.tmid j := by omega
          have hq := quicklogLo_le_log (a := M_SCALE - B.tmid j) (b := M_SCALE) hsub_pos (by norm_num [M_SCALE])
          have h1mt : ((M_SCALE - B.tmid j : ℕ) : ℝ) / (M_SCALE : ℝ) = 1 - tR := by
            rw [Nat.cast_sub htM.le, sub_div, div_self hM_pos.ne']
          rwa [h1mt] at hq
        have htan_bound : ∀ (idx : Fin B.K),
            (-(B.node idx.val : ℤ) * quicklogLo (B.tmid j) M_SCALE -
              ((G_SCALE - B.node idx.val : ℕ) : ℤ) * quicklogLo (M_SCALE - B.tmid j) M_SCALE -
              B.eLo idx.val ≤ B.err idx.val) → (-((B.node idx.val : ℝ) / (G_SCALE : ℝ)) * Real.log tR -
              (1 - (B.node idx.val : ℝ) / (G_SCALE : ℝ)) * Real.log (1 - tR)) -
              binEnt ((B.node idx.val : ℝ) / (G_SCALE : ℝ)) ≤ (B.err idx.val : ℝ) / ((G_SCALE : ℝ) * (UNIT : ℝ)) := by
          intro idx hineq
          have hleG : B.node idx.val ≤ G_SCALE := (hnode_prop idx.val idx.isLt).1
          have h1mx : ((G_SCALE - B.node idx.val : ℕ) : ℝ) / (G_SCALE : ℝ) = 1 - (B.node idx.val : ℝ) / (G_SCALE : ℝ) := by
            rw [Nat.cast_sub hleG, sub_div, div_self hG_pos.ne']
          have hx_nn : (0 : ℝ) ≤ (B.node idx.val : ℝ) / (G_SCALE : ℝ) := by positivity
          have h1mx_nn : (0 : ℝ) ≤ 1 - (B.node idx.val : ℝ) / (G_SCALE : ℝ) := by
            rw [← h1mx]; positivity
          have hm1 := mul_le_mul_of_nonneg_left hlog1 hx_nn
          have hm2 := mul_le_mul_of_nonneg_left hlog2 h1mx_nn
          have hineqR : (-(B.node idx.val : ℝ) * (quicklogLo (B.tmid j) M_SCALE : ℝ) -
                ((G_SCALE - B.node idx.val : ℕ) : ℝ) * (quicklogLo (M_SCALE - B.tmid j) M_SCALE : ℝ) -
                (B.eLo idx.val : ℝ)) / ((G_SCALE : ℝ) * (UNIT : ℝ)) ≤
              (B.err idx.val : ℝ) / ((G_SCALE : ℝ) * (UNIT : ℝ)) := by
            refine div_le_div_of_nonneg_right ?_ hGU_pos.le
            exact_mod_cast hineq
          have hsplit : (-(B.node idx.val : ℝ) * (quicklogLo (B.tmid j) M_SCALE : ℝ) -
                ((G_SCALE - B.node idx.val : ℕ) : ℝ) * (quicklogLo (M_SCALE - B.tmid j) M_SCALE : ℝ) -
                (B.eLo idx.val : ℝ)) / ((G_SCALE : ℝ) * (UNIT : ℝ)) =
              -((B.node idx.val : ℝ) / (G_SCALE : ℝ)) * ((quicklogLo (B.tmid j) M_SCALE : ℝ) / (UNIT : ℝ)) -
              (1 - (B.node idx.val : ℝ) / (G_SCALE : ℝ)) * ((quicklogLo (M_SCALE - B.tmid j) M_SCALE : ℝ) / (UNIT : ℝ)) -
              (B.eLo idx.val : ℝ) / ((G_SCALE : ℝ) * (UNIT : ℝ)) := by
            rw [← h1mx]; ring
          have heL := heLo_le idx
          linarith
        exact ⟨tR, ⟨htR0, htR1⟩, htan_bound ⟨j, by omega⟩ (by linarith [hi.1]),
               htan_bound ⟨j + 1, hj⟩ (by linarith [hi.2])⟩ }
  have hPB_unflipped : ∀ j k : Fin B.V, PredBound (vec4ToReal (B.vert j.val)) (vec4ToReal (B.vert k.val)) := by
    intro j k
    have hvpos : ∀ v : Fin B.V, 0 < (B.vert v.val).1 ∧ 0 < (B.vert v.val).2.1 ∧
        0 < (B.vert v.val).2.2.1 ∧ 0 < (B.vert v.val).2.2.2 := fun v => by
      simpa only [checkVertPos, decide_eq_true_eq] using hverts v.val v.isLt
    by_cases hkj : k.val ≤ j.val
    · rcases hvpairs j.val k.val j.isLt hkj with ⟨wit, hw⟩
      exact checkVPair_sound (hvpos j) (hvpos k) hw
    · have hjk : j.val ≤ k.val := by omega
      rcases hvpairs k.val j.val k.isLt hjk with ⟨wit, hw⟩
      exact (checkVPair_sound (hvpos k) (hvpos j) hw).symm
  have hPB_both : ∀ a b : Fin (2 * B.V),
      PredBound (vec4ToReal (B.vertBoth a.val)) (vec4ToReal (B.vertBoth b.val)) := by
    intro a b
    unfold BandData.vertBoth
    by_cases ha : a.val < B.V <;> by_cases hb : b.val < B.V <;> simp only [ha, hb, ↓reduceIte]
    · exact hPB_unflipped ⟨a.val, ha⟩ ⟨b.val, hb⟩
    · have hb' : b.val - B.V < B.V := by have := b.isLt; omega
      have h := (hPB_unflipped ⟨a.val, ha⟩ ⟨b.val - B.V, hb'⟩).swapRight
      rwa [show vec4ToReal (vec4Flip (B.vert (b.val - B.V))) =
        swapMid (vec4ToReal (B.vert (b.val - B.V))) from funext (vec4ToReal_flip _)]
    · have ha' : a.val - B.V < B.V := by have := a.isLt; omega
      have h := (hPB_unflipped ⟨a.val - B.V, ha'⟩ ⟨b.val, hb⟩).swapLeft
      rwa [show vec4ToReal (vec4Flip (B.vert (a.val - B.V))) =
        swapMid (vec4ToReal (B.vert (a.val - B.V))) from funext (vec4ToReal_flip _)]
    · have ha' : a.val - B.V < B.V := by have := a.isLt; omega
      have hb' : b.val - B.V < B.V := by have := b.isLt; omega
      have h := ((hPB_unflipped ⟨a.val - B.V, ha'⟩ ⟨b.val - B.V, hb'⟩).swapLeft).swapRight
      rwa [show vec4ToReal (vec4Flip (B.vert (a.val - B.V))) =
            swapMid (vec4ToReal (B.vert (a.val - B.V))) from funext (vec4ToReal_flip _),
           show vec4ToReal (vec4Flip (B.vert (b.val - B.V))) =
            swapMid (vec4ToReal (B.vert (b.val - B.V))) from funext (vec4ToReal_flip _)]
  let rawT : Fin B.K → Fin B.K → Fin 4 → ℝ := fun k₁ k₂ s =>
    (vec4Get (evalMixVec B (B.mix k₁.val k₂.val)) s : ℝ) / (M2_SCALE : ℝ)
  let tWeight : Fin B.K → Fin B.K → Fin 4 → ℝ := fun k₁ k₂ =>
    if k₁.val ≤ k₂.val then rawT k₁ k₂ else swapMid (rawT k₂ k₁)
  have hnp_extract : ∀ (k₁ k₂ : Fin B.K), k₁.val ≤ k₂.val → checkMixList B.V (B.mix k₁.val k₂.val) = true ∧
      (∀ s : Fin 4, 0 < vec4Get (evalMixVec B (B.mix k₁.val k₂.val)) s) ∧ (let x := B.node k₁.val
       let y := B.node k₂.val
       let t := evalMixVec B (B.mix k₁.val k₂.val)
       let logTerm (cnt val : ℕ) : ℤ := if cnt = 0 then 0 else (cnt : ℤ) * quicklogLo val M2_SCALE
       let logsInt : ℤ :=
         logTerm (x * y) t.1 + logTerm (x * (G_SCALE - y)) t.2.1 +
         logTerm ((G_SCALE - x) * y) t.2.2.1 + logTerm ((G_SCALE - x) * (G_SCALE - y)) t.2.2.2
       (B.hiNum : ℤ) * (100000 : ℤ) * (UNIT : ℤ) * (P_SCALE : ℤ) ≤ 4 * (P_SCALE : ℤ) * logsInt +
         (G_SCALE : ℤ) * (P_SCALE : ℤ) * (B.eLo k₁.val + B.eLo k₂.val) + 2 * (P_SCALE : ℤ) * hbLo (x * y) (G_SCALE * G_SCALE) -
         3 * (G_SCALE : ℤ) * (P_SCALE : ℤ) * (B.err k₁.val + B.err k₂.val) -
         scaledCost B k₁.val k₂.val - scaledCost B k₂.val k₁.val) := by
    intro k₁ k₂ hle
    have hc := hnpairs k₁.val k₂.val hle k₂.isLt
    have h1 : checkMixList B.V (B.mix k₁.val k₂.val) = true := by
      by_contra h
      have h' : checkMixList B.V (B.mix k₁.val k₂.val) = false := Bool.eq_false_iff.mpr h
      simp [checkNodePair, h'] at hc
    have h2 : 0 < (evalMixVec B (B.mix k₁.val k₂.val)).1 ∧ 0 < (evalMixVec B (B.mix k₁.val k₂.val)).2.1 ∧
        0 < (evalMixVec B (B.mix k₁.val k₂.val)).2.2.1 ∧ 0 < (evalMixVec B (B.mix k₁.val k₂.val)).2.2.2 := by
      by_contra h
      simp [checkNodePair, h1, h] at hc
    have h2' : decide (0 < (evalMixVec B (B.mix k₁.val k₂.val)).1 ∧ 0 < (evalMixVec B (B.mix k₁.val k₂.val)).2.1 ∧
        0 < (evalMixVec B (B.mix k₁.val k₂.val)).2.2.1 ∧
        0 < (evalMixVec B (B.mix k₁.val k₂.val)).2.2.2) = true := decide_eq_true h2
    have hnot1 : (!checkMixList B.V (B.mix k₁.val k₂.val)) = false := by simp [h1]
    have hnot2 : (!decide (0 < (evalMixVec B (B.mix k₁.val k₂.val)).1 ∧ 0 < (evalMixVec B (B.mix k₁.val k₂.val)).2.1 ∧
        0 < (evalMixVec B (B.mix k₁.val k₂.val)).2.2.1 ∧ 0 < (evalMixVec B (B.mix k₁.val k₂.val)).2.2.2)) = false := by simp [h2']
    unfold checkNodePair at hc; dsimp only at hc
    rw [hnot1, hnot2] at hc
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hc
    refine ⟨h1, fun s => ?_, hc⟩
    fin_cases s <;> simp [vec4Get] <;> tauto
  have ht_pos : ∀ k₁ k₂ s, 0 < tWeight k₁ k₂ s := by
    intro k₁ k₂ s
    have hM2_pos : (0 : ℝ) < (M2_SCALE : ℝ) := by norm_num [M2_SCALE, M_SCALE]
    dsimp only [tWeight, rawT]
    split_ifs with hle
    · exact div_pos (Nat.cast_pos.mpr ((hnp_extract k₁ k₂ hle).2.1 s)) hM2_pos
    · have hle' : k₂.val ≤ k₁.val := by omega
      have := (hnp_extract k₂ k₁ hle').2.1
      fin_cases s <;> simp only [swapMid] <;> exact div_pos (Nat.cast_pos.mpr (this _)) hM2_pos
  have hPB_raw : ∀ k₁ k₂ k₃ k₄ : Fin B.K, k₁.val ≤ k₂.val → k₃.val ≤ k₄.val → PredBound (rawT k₁ k₂) (rawT k₃ k₄) := by
    intro k₁ k₂ k₃ k₄ h12 h34
    have hm1 := denseWeight_props B (B.mix k₁.val k₂.val) (hnp_extract k₁ k₂ h12).1
    have hm2 := denseWeight_props B (B.mix k₃.val k₄.val) (hnp_extract k₃ k₄ h34).1
    have hpb := PredBound_convex_combo
      (fun idx : Fin (2 * B.V) => vec4ToReal (B.vertBoth idx.val))
      (fun idx : Fin (2 * B.V) => vec4ToReal (B.vertBoth idx.val))
      (denseWeight B (B.mix k₁.val k₂.val))
      (denseWeight B (B.mix k₃.val k₄.val))
      hm1.1 hm1.2.1 hm2.1 hm2.2.1 hPB_both
    have heq1 : (fun s => ∑ idx : Fin (2 * B.V), denseWeight B (B.mix k₁.val k₂.val) idx *
        vec4ToReal (B.vertBoth idx.val) s) = rawT k₁ k₂ := funext hm1.2.2
    have heq2 : (fun s => ∑ idx : Fin (2 * B.V), denseWeight B (B.mix k₃.val k₄.val) idx *
        vec4ToReal (B.vertBoth idx.val) s) = rawT k₃ k₄ := funext hm2.2.2
    rwa [heq1, heq2] at hpb
  have htable : ∀ k₁ k₂ k₃ k₄ : Fin B.K, TableBound (tWeight k₁ k₂) (tWeight k₃ k₄) := by
    intro k₁ k₂ k₃ k₄
    apply PredBound_imp_table_bound (ht_pos k₁ k₂) (ht_pos k₃ k₄)
    dsimp only [tWeight]
    split_ifs with h12 h34 h34
    · exact hPB_raw k₁ k₂ k₃ k₄ h12 h34
    · exact (hPB_raw k₁ k₂ k₄ k₃ h12 (by omega)).swapRight
    · exact (hPB_raw k₂ k₁ k₃ k₄ (by omega) h34).swapLeft
    · exact ((hPB_raw k₂ k₁ k₄ k₃ (by omega) (by omega)).swapLeft).swapRight
  let costR : Fin B.K → Fin B.K → ℝ := fun k₁ k₂ =>
    ((B.priceA k₁.val : ℝ) / (P_SCALE : ℝ)) * (Grid.nodes k₂ - (6088 : ℝ) / 10000) +
    ((B.priceF k₁.val : ℝ) / (P_SCALE : ℝ)) * (binEnt (Grid.nodes k₂) + Grid.err k₂ - (B.loNum : ℝ) / 1000) +
    ((B.priceG k₁.val : ℝ) / (P_SCALE : ℝ)) * ((B.hiNum : ℝ) / 1000 - binEnt (Grid.nodes k₂))
  have hcost_le : ∀ k₁ k₂ : Fin B.K,
      costR k₁ k₂ ≤ (scaledCost B k₁.val k₂.val : ℝ) / (2 * (G_SCALE : ℝ) ^ 2 * (UNIT : ℝ) * (P_SCALE : ℝ)) := by
    intro k₁ k₂
    have hD_pos : (0 : ℝ) < 2 * (G_SCALE : ℝ) ^ 2 * (UNIT : ℝ) * (P_SCALE : ℝ) := by positivity
    have h1 : binEnt (Grid.nodes k₂) ≤ (B.eHi k₂.val : ℝ) / ((G_SCALE : ℝ) * (UNIT : ℝ)) := heHi_ge k₂
    have h2 : (B.eLo k₂.val : ℝ) / ((G_SCALE : ℝ) * (UNIT : ℝ)) ≤ binEnt (Grid.nodes k₂) := heLo_le k₂
    have hf_nn : (0 : ℝ) ≤ (B.priceF k₁.val : ℝ) / (P_SCALE : ℝ) := by positivity
    have hg_nn : (0 : ℝ) ≤ (B.priceG k₁.val : ℝ) / (P_SCALE : ℝ) := by positivity
    have hup : costR k₁ k₂ ≤ ((B.priceA k₁.val : ℝ) / (P_SCALE : ℝ)) * (Grid.nodes k₂ - (6088 : ℝ) / 10000) +
        ((B.priceF k₁.val : ℝ) / (P_SCALE : ℝ)) *
          ((B.eHi k₂.val : ℝ) / ((G_SCALE : ℝ) * (UNIT : ℝ)) + Grid.err k₂ - (B.loNum : ℝ) / 1000) +
        ((B.priceG k₁.val : ℝ) / (P_SCALE : ℝ)) *
          ((B.hiNum : ℝ) / 1000 - (B.eLo k₂.val : ℝ) / ((G_SCALE : ℝ) * (UNIT : ℝ))) := by
      unfold costR
      have hm1 := mul_le_mul_of_nonneg_left (show binEnt (Grid.nodes k₂) + Grid.err k₂ - (B.loNum : ℝ) / 1000 ≤
          (B.eHi k₂.val : ℝ) / ((G_SCALE : ℝ) * (UNIT : ℝ)) + Grid.err k₂ - (B.loNum : ℝ) / 1000 by linarith) hf_nn
      have hm2 := mul_le_mul_of_nonneg_left (show (B.hiNum : ℝ) / 1000 - binEnt (Grid.nodes k₂) ≤
          (B.hiNum : ℝ) / 1000 - (B.eLo k₂.val : ℝ) / ((G_SCALE : ℝ) * (UNIT : ℝ)) by linarith) hg_nn
      linarith
    have heq : ((B.priceA k₁.val : ℝ) / (P_SCALE : ℝ)) * (Grid.nodes k₂ - (6088 : ℝ) / 10000) +
        ((B.priceF k₁.val : ℝ) / (P_SCALE : ℝ)) *
          ((B.eHi k₂.val : ℝ) / ((G_SCALE : ℝ) * (UNIT : ℝ)) + Grid.err k₂ - (B.loNum : ℝ) / 1000) +
        ((B.priceG k₁.val : ℝ) / (P_SCALE : ℝ)) * ((B.hiNum : ℝ) / 1000 - (B.eLo k₂.val : ℝ) / ((G_SCALE : ℝ) * (UNIT : ℝ))) =
        (scaledCost B k₁.val k₂.val : ℝ) / (2 * (G_SCALE : ℝ) ^ 2 * (UNIT : ℝ) * (P_SCALE : ℝ)) := by
      simp only [scaledCost, Grid, GU_MILLI, G_SCALE, UNIT, P_SCALE]
      push_cast; ring
    linarith
  have hpair_le : ∀ k₁ k₂ : Fin B.K, k₁.val ≤ k₂.val → (1 : ℝ) / 20000 * ((B.hiNum : ℝ) / 1000) + costR k₁ k₂ + costR k₂ k₁ ≤
      2 * (∑ s : Fin 4, stateProb (Grid.nodes k₁) (Grid.nodes k₂) s * Real.log (rawT k₁ k₂ s)) +
      (1 / 2 : ℝ) * (binEnt (Grid.nodes k₁) + binEnt (Grid.nodes k₂)) + binEnt (Grid.nodes k₁ * Grid.nodes k₂) -
      (3 / 2 : ℝ) * (Grid.err k₁ + Grid.err k₂) := by
    intro k₁ k₂ hle
    rcases hnp_extract k₁ k₂ hle with ⟨_, htpos, hineq⟩
    have hx_le : B.node k₁.val ≤ G_SCALE := (hnode_prop k₁.val k₁.isLt).1
    have hy_le : B.node k₂.val ≤ G_SCALE := (hnode_prop k₂.val k₂.isLt).1
    have hlog_each : ∀ (cnt val : ℕ), 0 < val → ((if cnt = 0 then (0 : ℤ) else (cnt : ℤ) * quicklogLo val M2_SCALE : ℤ) : ℝ) /
          ((G_SCALE : ℝ) ^ 2 * (UNIT : ℝ)) ≤ ((cnt : ℝ) / (G_SCALE : ℝ) ^ 2) * Real.log ((val : ℝ) / (M2_SCALE : ℝ)) := by
      intro cnt val hval
      by_cases hc : cnt = 0
      · simp [hc]
      · simp only [hc, ↓reduceIte, Int.cast_mul, Int.cast_natCast]
        have hql := quicklogLo_le_log hval (by norm_num [M2_SCALE, M_SCALE] : 0 < M2_SCALE)
        have hrew : (cnt : ℝ) * (quicklogLo val M2_SCALE : ℝ) / ((G_SCALE : ℝ) ^ 2 * (UNIT : ℝ)) =
            ((cnt : ℝ) / (G_SCALE : ℝ) ^ 2) * ((quicklogLo val M2_SCALE : ℝ) / (UNIT : ℝ)) := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_left hql (by positivity)
    set t := evalMixVec B (B.mix k₁.val k₂.val)
    set x := B.node k₁.val
    set y := B.node k₂.val
    have hsp0 : stateProb (Grid.nodes k₁) (Grid.nodes k₂) 0 = ((x * y : ℕ) : ℝ) / (G_SCALE : ℝ) ^ 2 := by
      simp only [stateProb, Grid, x, y]; push_cast; ring
    have hsp1 : stateProb (Grid.nodes k₁) (Grid.nodes k₂) 1 = ((x * (G_SCALE - y) : ℕ) : ℝ) / (G_SCALE : ℝ) ^ 2 := by
      simp only [stateProb, Grid, x, y]; rw [Nat.cast_mul, Nat.cast_sub hy_le]; field_simp [hG_pos.ne']; ring
    have hsp2 : stateProb (Grid.nodes k₁) (Grid.nodes k₂) 2 = (((G_SCALE - x) * y : ℕ) : ℝ) / (G_SCALE : ℝ) ^ 2 := by
      simp only [stateProb, Grid, x, y]; rw [Nat.cast_mul, Nat.cast_sub hx_le]; field_simp [hG_pos.ne']; ring
    have hsp3 : stateProb (Grid.nodes k₁) (Grid.nodes k₂) 3 = (((G_SCALE - x) * (G_SCALE - y) : ℕ) : ℝ) / (G_SCALE : ℝ) ^ 2 := by
      simp only [stateProb, Grid, x, y]; rw [Nat.cast_mul, Nat.cast_sub hx_le, Nat.cast_sub hy_le]; field_simp [hG_pos.ne']; ring
    have hlogs : (((if x * y = 0 then (0 : ℤ) else ((x * y : ℕ) : ℤ) * quicklogLo t.1 M2_SCALE) +
          (if x * (G_SCALE - y) = 0 then 0 else ((x * (G_SCALE - y) : ℕ) : ℤ) * quicklogLo t.2.1 M2_SCALE) +
          (if (G_SCALE - x) * y = 0 then 0 else (((G_SCALE - x) * y : ℕ) : ℤ) * quicklogLo t.2.2.1 M2_SCALE) +
          (if (G_SCALE - x) * (G_SCALE - y) = 0 then 0 else (((G_SCALE - x) * (G_SCALE - y) : ℕ) : ℤ) * quicklogLo t.2.2.2 M2_SCALE) : ℤ) : ℝ) /
          ((G_SCALE : ℝ) ^ 2 * (UNIT : ℝ)) ≤
        ∑ s : Fin 4, stateProb (Grid.nodes k₁) (Grid.nodes k₂) s * Real.log (rawT k₁ k₂ s) := by
      rw [Fin.sum_univ_four, hsp0, hsp1, hsp2, hsp3]
      simp only [Int.cast_add, add_div]
      have hl0 := hlog_each (x * y) t.1 (htpos 0)
      have hl1 := hlog_each (x * (G_SCALE - y)) t.2.1 (htpos 1)
      have hl2 := hlog_each ((G_SCALE - x) * y) t.2.2.1 (htpos 2)
      have hl3 := hlog_each ((G_SCALE - x) * (G_SCALE - y)) t.2.2.2 (htpos 3)
      have hr0 : rawT k₁ k₂ 0 = (t.1 : ℝ) / (M2_SCALE : ℝ) := rfl
      have hr1 : rawT k₁ k₂ 1 = (t.2.1 : ℝ) / (M2_SCALE : ℝ) := rfl
      have hr2 : rawT k₁ k₂ 2 = (t.2.2.1 : ℝ) / (M2_SCALE : ℝ) := rfl
      have hr3 : rawT k₁ k₂ 3 = (t.2.2.2 : ℝ) / (M2_SCALE : ℝ) := rfl
      rw [hr0, hr1, hr2, hr3]
      linarith
    have hhxy : ((hbLo (x * y) (G_SCALE * G_SCALE) : ℤ) : ℝ) / ((G_SCALE : ℝ) ^ 2 * (UNIT : ℝ)) ≤
        binEnt (Grid.nodes k₁ * Grid.nodes k₂) := by
      have h1 := hbLo_le_binEnt (x := x * y) (n := G_SCALE * G_SCALE)
        (by norm_num [G_SCALE]) (Nat.mul_le_mul hx_le hy_le)
      have harg : ((x * y : ℕ) : ℝ) / ((G_SCALE * G_SCALE : ℕ) : ℝ) = Grid.nodes k₁ * Grid.nodes k₂ := by
        simp only [Grid]; push_cast; ring
      have hden : ((G_SCALE * G_SCALE * UNIT : ℕ) : ℝ) = (G_SCALE : ℝ) ^ 2 * (UNIT : ℝ) := by
        push_cast; ring
      rwa [harg, hden] at h1
    have hD_pos : (0 : ℝ) < 2 * (G_SCALE : ℝ) ^ 2 * (UNIT : ℝ) * (P_SCALE : ℝ) := by positivity
    have hineqR : ((B.hiNum : ℝ) * (100000 : ℝ) * (UNIT : ℝ) * (P_SCALE : ℝ)) /
          (2 * (G_SCALE : ℝ) ^ 2 * (UNIT : ℝ) * (P_SCALE : ℝ)) ≤ (4 * (P_SCALE : ℝ) *
          (((if x * y = 0 then (0 : ℤ) else ((x * y : ℕ) : ℤ) * quicklogLo t.1 M2_SCALE) +
            (if x * (G_SCALE - y) = 0 then 0 else ((x * (G_SCALE - y) : ℕ) : ℤ) * quicklogLo t.2.1 M2_SCALE) +
            (if (G_SCALE - x) * y = 0 then 0 else (((G_SCALE - x) * y : ℕ) : ℤ) * quicklogLo t.2.2.1 M2_SCALE) +
            (if (G_SCALE - x) * (G_SCALE - y) = 0 then 0 else (((G_SCALE - x) * (G_SCALE - y) : ℕ) : ℤ) * quicklogLo t.2.2.2 M2_SCALE) : ℤ) : ℝ) +
          (G_SCALE : ℝ) * (P_SCALE : ℝ) * ((B.eLo k₁.val : ℝ) + (B.eLo k₂.val : ℝ)) +
          2 * (P_SCALE : ℝ) * ((hbLo (x * y) (G_SCALE * G_SCALE) : ℤ) : ℝ) -
          3 * (G_SCALE : ℝ) * (P_SCALE : ℝ) * ((B.err k₁.val : ℝ) + (B.err k₂.val : ℝ)) -
          (scaledCost B k₁.val k₂.val : ℝ) - (scaledCost B k₂.val k₁.val : ℝ)) /
          (2 * (G_SCALE : ℝ) ^ 2 * (UNIT : ℝ) * (P_SCALE : ℝ)) := by
      refine div_le_div_of_nonneg_right ?_ hD_pos.le
      exact_mod_cast hineq
    have hL_simpl : ((B.hiNum : ℝ) * (100000 : ℝ) * (UNIT : ℝ) * (P_SCALE : ℝ)) /
          (2 * (G_SCALE : ℝ) ^ 2 * (UNIT : ℝ) * (P_SCALE : ℝ)) = (1 : ℝ) / 20000 * ((B.hiNum : ℝ) / 1000) := by
      simp only [G_SCALE, UNIT, P_SCALE]; push_cast; ring
    have hR_simpl : (4 * (P_SCALE : ℝ) * (((if x * y = 0 then (0 : ℤ) else ((x * y : ℕ) : ℤ) * quicklogLo t.1 M2_SCALE) +
            (if x * (G_SCALE - y) = 0 then 0 else ((x * (G_SCALE - y) : ℕ) : ℤ) * quicklogLo t.2.1 M2_SCALE) +
            (if (G_SCALE - x) * y = 0 then 0 else (((G_SCALE - x) * y : ℕ) : ℤ) * quicklogLo t.2.2.1 M2_SCALE) +
            (if (G_SCALE - x) * (G_SCALE - y) = 0 then 0 else (((G_SCALE - x) * (G_SCALE - y) : ℕ) : ℤ) * quicklogLo t.2.2.2 M2_SCALE) : ℤ) : ℝ) +
          (G_SCALE : ℝ) * (P_SCALE : ℝ) * ((B.eLo k₁.val : ℝ) + (B.eLo k₂.val : ℝ)) +
          2 * (P_SCALE : ℝ) * ((hbLo (x * y) (G_SCALE * G_SCALE) : ℤ) : ℝ) -
          3 * (G_SCALE : ℝ) * (P_SCALE : ℝ) * ((B.err k₁.val : ℝ) + (B.err k₂.val : ℝ)) -
          (scaledCost B k₁.val k₂.val : ℝ) - (scaledCost B k₂.val k₁.val : ℝ)) /
          (2 * (G_SCALE : ℝ) ^ 2 * (UNIT : ℝ) * (P_SCALE : ℝ)) =
        2 * ((((if x * y = 0 then (0 : ℤ) else ((x * y : ℕ) : ℤ) * quicklogLo t.1 M2_SCALE) +
            (if x * (G_SCALE - y) = 0 then 0 else ((x * (G_SCALE - y) : ℕ) : ℤ) * quicklogLo t.2.1 M2_SCALE) +
            (if (G_SCALE - x) * y = 0 then 0 else (((G_SCALE - x) * y : ℕ) : ℤ) * quicklogLo t.2.2.1 M2_SCALE) +
            (if (G_SCALE - x) * (G_SCALE - y) = 0 then 0 else (((G_SCALE - x) * (G_SCALE - y) : ℕ) : ℤ) * quicklogLo t.2.2.2 M2_SCALE) : ℤ) : ℝ) /
            ((G_SCALE : ℝ) ^ 2 * (UNIT : ℝ))) + (1 / 2 : ℝ) * ((B.eLo k₁.val : ℝ) / ((G_SCALE : ℝ) * (UNIT : ℝ)) +
                       (B.eLo k₂.val : ℝ) / ((G_SCALE : ℝ) * (UNIT : ℝ))) +
        ((hbLo (x * y) (G_SCALE * G_SCALE) : ℤ) : ℝ) / ((G_SCALE : ℝ) ^ 2 * (UNIT : ℝ)) -
        (3 / 2 : ℝ) * (Grid.err k₁ + Grid.err k₂) -
        (scaledCost B k₁.val k₂.val : ℝ) / (2 * (G_SCALE : ℝ) ^ 2 * (UNIT : ℝ) * (P_SCALE : ℝ)) -
        (scaledCost B k₂.val k₁.val : ℝ) / (2 * (G_SCALE : ℝ) ^ 2 * (UNIT : ℝ) * (P_SCALE : ℝ)) := by
      simp only [Grid]; field_simp [hG_pos.ne', hU_pos.ne', hP_pos.ne']; ring
    have he1 := heLo_le k₁
    have he2 := heLo_le k₂
    have hc1 := hcost_le k₁ k₂
    have hc2 := hcost_le k₂ k₁
    linarith
  have hpair_all : ∀ k₁ k₂ : Fin B.K,
      (1 : ℝ) / 20000 * ((B.hiNum : ℝ) / 1000) + costR k₁ k₂ + costR k₂ k₁ ≤
      2 * (∑ s : Fin 4, stateProb (Grid.nodes k₁) (Grid.nodes k₂) s * Real.log (tWeight k₁ k₂ s)) +
      (1 / 2 : ℝ) * (binEnt (Grid.nodes k₁) + binEnt (Grid.nodes k₂)) + binEnt (Grid.nodes k₁ * Grid.nodes k₂) -
      (3 / 2 : ℝ) * (Grid.err k₁ + Grid.err k₂) := by
    intro k₁ k₂
    dsimp only [tWeight]
    split_ifs with hle
    · exact hpair_le k₁ k₂ hle
    · have hle' : k₂.val ≤ k₁.val := by omega
      have h := hpair_le k₂ k₁ hle'
      have hlog_swap : ∑ s : Fin 4, stateProb (Grid.nodes k₁) (Grid.nodes k₂) s * Real.log (swapMid (rawT k₂ k₁) s) =
          ∑ s : Fin 4, stateProb (Grid.nodes k₂) (Grid.nodes k₁) s * Real.log (rawT k₂ k₁ s) := by
        simp only [Fin.sum_univ_four, stateProb, swapMid]
        have h0 : Grid.nodes k₁ * Grid.nodes k₂ = Grid.nodes k₂ * Grid.nodes k₁ := mul_comm _ _
        have h3 : (1 - Grid.nodes k₁) * (1 - Grid.nodes k₂) = (1 - Grid.nodes k₂) * (1 - Grid.nodes k₁) := mul_comm _ _
        have h1 : Grid.nodes k₁ * (1 - Grid.nodes k₂) = (1 - Grid.nodes k₂) * Grid.nodes k₁ := mul_comm _ _
        have h2 : (1 - Grid.nodes k₁) * Grid.nodes k₂ = Grid.nodes k₂ * (1 - Grid.nodes k₁) := mul_comm _ _
        simp [h0, h1, h2, h3]; ring
      rw [hlog_swap, mul_comm (Grid.nodes k₁) (Grid.nodes k₂)]
      linarith
  have href := refinement_site_bound Grid μ coord tWeight ht_pos htable
  set lam := labelPrior Grid μ coord
  have havg_ge : ∑ k₁ : Fin B.K, ∑ k₂ : Fin B.K, lam.p k₁ * lam.p k₂ *
        ((1 : ℝ) / 20000 * ((B.hiNum : ℝ) / 1000) + costR k₁ k₂ + costR k₂ k₁) ≤ S_site μ coord := by
    refine le_trans ?_ href
    refine Finset.sum_le_sum fun k₁ _ => Finset.sum_le_sum fun k₂ _ => ?_
    exact mul_le_mul_of_nonneg_left (hpair_all k₁ k₂) (mul_nonneg (lam.nonneg k₁) (lam.nonneg k₂))
  have hcost_avg_nn : 0 ≤ ∑ k₁ : Fin B.K, ∑ k₂ : Fin B.K, lam.p k₁ * lam.p k₂ * costR k₁ k₂ := by
    have hmean := labelPrior_mean Grid μ coord
    have hgap := labelPrior_ent_gap Grid μ coord
    have hsplit : ∑ k₁ : Fin B.K, ∑ k₂ : Fin B.K, lam.p k₁ * lam.p k₂ * costR k₁ k₂ =
        (∑ k₁ : Fin B.K, lam.p k₁ * ((B.priceA k₁.val : ℝ) / (P_SCALE : ℝ))) *
          ((∑ k₂ : Fin B.K, lam.p k₂ * Grid.nodes k₂) - (6088 : ℝ) / 10000) +
        (∑ k₁ : Fin B.K, lam.p k₁ * ((B.priceF k₁.val : ℝ) / (P_SCALE : ℝ))) *
          ((∑ k₂ : Fin B.K, lam.p k₂ * binEnt (Grid.nodes k₂)) +
           (∑ k₂ : Fin B.K, lam.p k₂ * Grid.err k₂) - (B.loNum : ℝ) / 1000) +
        (∑ k₁ : Fin B.K, lam.p k₁ * ((B.priceG k₁.val : ℝ) / (P_SCALE : ℝ))) *
          ((B.hiNum : ℝ) / 1000 - (∑ k₂ : Fin B.K, lam.p k₂ * binEnt (Grid.nodes k₂))) := by
      have hfac : ∀ (p q : Fin B.K → ℝ),
          ∑ k₁ : Fin B.K, ∑ k₂ : Fin B.K, lam.p k₁ * lam.p k₂ * (p k₁ * q k₂) =
          (∑ k₁ : Fin B.K, lam.p k₁ * p k₁) * (∑ k₂ : Fin B.K, lam.p k₂ * q k₂) := by
        intro p q
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₂ _ => by ring
      have hconst : ∀ (c : ℝ), ∑ k₂ : Fin B.K, lam.p k₂ * c = c := fun c => by
        rw [← Finset.sum_mul, lam.sum_eq_one, one_mul]
      unfold costR
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [hfac, hfac, hfac]
      simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, hconst]
      ring
    rw [hsplit]
    have hA_nn : 0 ≤ ∑ k₁ : Fin B.K, lam.p k₁ * ((B.priceA k₁.val : ℝ) / (P_SCALE : ℝ)) :=
      Finset.sum_nonneg fun k₁ _ => mul_nonneg (lam.nonneg k₁) (by positivity)
    have hF_nn : 0 ≤ ∑ k₁ : Fin B.K, lam.p k₁ * ((B.priceF k₁.val : ℝ) / (P_SCALE : ℝ)) :=
      Finset.sum_nonneg fun k₁ _ => mul_nonneg (lam.nonneg k₁) (by positivity)
    have hG_nn : 0 ≤ ∑ k₁ : Fin B.K, lam.p k₁ * ((B.priceG k₁.val : ℝ) / (P_SCALE : ℝ)) :=
      Finset.sum_nonneg fun k₁ _ => mul_nonneg (lam.nonneg k₁) (by positivity)
    have h1 : 0 ≤ (∑ k₂ : Fin B.K, lam.p k₂ * Grid.nodes k₂) - (6088 : ℝ) / 10000 := by
      have : ∑ k₂ : Fin B.K, lam.p k₂ * Grid.nodes k₂ = (μ.map (fun x => x coord)).p false := hmean
      linarith
    have h2 : 0 ≤ (∑ k₂ : Fin B.K, lam.p k₂ * binEnt (Grid.nodes k₂)) +
        (∑ k₂ : Fin B.K, lam.p k₂ * Grid.err k₂) - (B.loNum : ℝ) / 1000 := by
      dsimp only [lam] at hgap ⊢; linarith [hgap.2]
    have h3 : 0 ≤ (B.hiNum : ℝ) / 1000 - (∑ k₂ : Fin B.K, lam.p k₂ * binEnt (Grid.nodes k₂)) := by
      dsimp only [lam] at hgap ⊢; linarith [hgap.1]
    exact add_nonneg (add_nonneg (mul_nonneg hA_nn h1) (mul_nonneg hF_nn h2)) (mul_nonneg hG_nn h3)
  have hcost_swap : ∑ k₁ : Fin B.K, ∑ k₂ : Fin B.K, lam.p k₁ * lam.p k₂ * costR k₂ k₁ =
      ∑ k₁ : Fin B.K, ∑ k₂ : Fin B.K, lam.p k₁ * lam.p k₂ * costR k₁ k₂ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => by ring
  have hconst_avg : ∑ k₁ : Fin B.K, ∑ k₂ : Fin B.K, lam.p k₁ * lam.p k₂ * ((1 : ℝ) / 20000 * ((B.hiNum : ℝ) / 1000)) =
      (1 : ℝ) / 20000 * ((B.hiNum : ℝ) / 1000) := by
    have : ∀ k₁ k₂ : Fin B.K, lam.p k₁ * lam.p k₂ * ((1 : ℝ) / 20000 * ((B.hiNum : ℝ) / 1000)) =
        lam.p k₁ * (lam.p k₂ * ((1 : ℝ) / 20000 * ((B.hiNum : ℝ) / 1000))) := fun _ _ => by ring
    simp_rw [this, ← Finset.mul_sum, ← Finset.sum_mul, lam.sum_eq_one, one_mul]
  have hexp_avg : ∑ k₁ : Fin B.K, ∑ k₂ : Fin B.K, lam.p k₁ * lam.p k₂ *
        ((1 : ℝ) / 20000 * ((B.hiNum : ℝ) / 1000) + costR k₁ k₂ + costR k₂ k₁) = (1 : ℝ) / 20000 * ((B.hiNum : ℝ) / 1000) +
        2 * ∑ k₁ : Fin B.K, ∑ k₂ : Fin B.K, lam.p k₁ * lam.p k₂ * costR k₁ k₂ := by
    simp_rw [mul_add, Finset.sum_add_distrib, hconst_avg, hcost_swap]; ring
  linarith

end FranklUnionClosedEntropy
