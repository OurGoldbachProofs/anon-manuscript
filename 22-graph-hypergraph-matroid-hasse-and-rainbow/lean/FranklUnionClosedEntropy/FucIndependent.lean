/- The final chain-rule step adapts Jing Qian (2026), MIT license in LICENSE. -/
import FranklUnionClosedEntropy.FucShape
import FranklUnionClosedEntropy.FucSupportingLine

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true
set_option maxHeartbeats 850000

namespace FranklUnionClosedEntropy

noncomputable def ratioGap (x : ℝ) : ℝ := golden * entRatio (x ^ 2) - entRatio x

theorem ratioGap_deriv {x : ℝ} (h : 0 < x) (h' : x < 1) :
    HasDerivAt ratioGap (slopeNum x / x ^ 3) x := by
  have ha := hasDerivAt_entRatio (pow_pos h 2) (by nlinarith : x ^ 2 < 1)
  have hb := (ha.comp x (hasDerivAt_pow 2 x)).const_mul golden
  have hc := hb.fun_sub (hasDerivAt_entRatio h h')
  have hd : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
  convert hc using 1
  · rfl
  unfold slopeNum
  rw [hd, Real.log_mul (by linarith : 1 - x ≠ 0) (by linarith : 1 + x ≠ 0)]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

theorem ratioGap_at_golden : ratioGap golden = 0 := by
  have h : 0 < golden := by linarith [golden_bounds.1]
  have he : binEnt (golden ^ 2) = binEnt golden := by rw [golden_sq, binEnt_symm]
  unfold ratioGap entRatio
  rw [he]
  field_simp
  ring

theorem ratioGap_continuous : ContinuousOn ratioGap (Set.Ioc (0 : ℝ) 1) := by
  refine (continuousOn_const.mul (entRatio_continuousOn.comp (continuousOn_id.pow 2) ?_)).sub
    entRatio_continuousOn
  intro x hx
  exact ⟨pow_pos hx.1 2, pow_le_one₀ hx.1.le hx.2⟩

theorem boppana_upper_half {x : ℝ} (ha : golden ≤ x) (hb : x ≤ 1) :
    entRatio x ≤ golden * entRatio (x ^ 2) := by
  have h0 : 0 < golden := by linarith [golden_bounds.1]
  have hs : FallsOnce (fun t => slopeNum t / t ^ 3) golden := by
    intro z y hz hzy hy hn hp
    have hz' : 0 < z := h0.trans hz
    have hy' : 0 < y := hz'.trans hzy
    apply slope_sign z y hz hzy hy
    · rwa [div_lt_iff₀ (by positivity : 0 < z ^ 3), zero_mul] at hn
    · rwa [lt_div_iff₀ (by positivity : 0 < y ^ 3), zero_mul] at hp
  apply sub_nonneg.mp
  apply endpoint_min ratioGap_at_golden.ge _ _ _ hs ha hb
  · simp [ratioGap, entRatio_one]
  · exact ratioGap_continuous.mono fun t ht => ⟨h0.trans_le ht.1,ht.2⟩
  · exact fun t ht hu => ratioGap_deriv (h0.trans ht) hu

theorem independent_coordinate {n : ℕ} (μ : FinDist (Word n)) (i : Fin n)
    (hm : golden ≤ (μ.map (fun x => x i)).p false) :
    (μ.map (fun x => x i)).p false * e_site μ i ≤ golden * u_site μ i := by
  let m := (μ.map (fun x => x i)).p false
  have hg : 0 < golden := by linarith [golden_bounds.1]
  have hm0 : 0 < m := hg.trans_le hm
  have hm1 : m ≤ 1 := (μ.map _).le_one _
  have he : 0 ≤ e_site μ i := FinDist.Hcond_nonneg _ _ _
  rcases he.eq_or_lt with h|hp
  · rw [← h, mul_zero]
    exact mul_nonneg hg.le (FinDist.Hcond_nonneg _ _ _)
  obtain ⟨q,⟨hq0,hq1⟩,hq⟩ := exists_entRatio_eq (div_pos hp hm0)
  have he' : e_site μ i ≤ binEnt m :=
    (FinDist.Hcond_le_H μ (fun x => x i) (FinDist.prefMask i.val)).trans_eq (FinDist.ent_bool _)
  have hmq : m ≤ q := by
    by_contra! h
    have ht := entRatio_strictAntiOn ⟨hq0,hq1.le⟩ ⟨hm0,hm1⟩ h
    rw [hq] at ht
    exact ht.not_ge (div_le_div_of_nonneg_right he' hm0.le)
  have hu := u_site_ge_sq_entRatio μ i hq0 hq1 hm0 hq
  calc m * e_site μ i = m ^ 2 * entRatio q := by rw [hq]; field_simp
       _ ≤ m ^ 2 * (golden * entRatio (q ^ 2)) :=
          mul_le_mul_of_nonneg_left (boppana_upper_half (le_trans hm hmq) hq1.le) (sq_nonneg m)
       _ = golden * (m ^ 2 * entRatio (q ^ 2)) := by ring
       _ ≤ golden * u_site μ i := mul_le_mul_of_nonneg_left hu hg.le

theorem independent_union_chain {n : ℕ} (μ : FinDist (Word n)) : ∑ i : Fin n, u_site μ i ≤ (unionDist μ).ent := by
    have hu_le : ∀ i : Fin n,
        u_site μ i ≤ (resampDist μ).Hcond (fun ω => bitOr ω.1 ω.2.1 i)
          (fun ω => FinDist.prefMask i.val (bitOr ω.1 ω.2.1)) := by
      intro i
      let φ : Word n × Word n → Word n :=
        fun p j => if j.val < i.val then p.1 j || p.2 j else false
      have hcomp : (fun ω : Quad n => FinDist.prefMask i.val (bitOr ω.1 ω.2.1)) =
          fun ω => φ (pastRet1 i ω) := by
        funext ω j
        simp only [φ, pastRet1, FinDist.prefMask, bitOr]
        split_ifs <;> rfl
      rw [hcomp]
      exact FinDist.Hcond_le_Hcond_comp (resampDist μ) (fun ω => ω.1 i || ω.2.1 i) (pastRet1 i) φ
    calc ∑ i : Fin n, u_site μ i
        ≤ ∑ i : Fin n, (resampDist μ).Hcond (fun ω => bitOr ω.1 ω.2.1 i)
            (fun ω => FinDist.prefMask i.val (bitOr ω.1 ω.2.1)) :=
          Finset.sum_le_sum fun i _ => hu_le i
      _ = (resampDist μ).H (fun ω => bitOr ω.1 ω.2.1) :=
          (FinDist.H_word_chain_rule (resampDist μ) (fun ω => bitOr ω.1 ω.2.1)).symm
      _ = (unionDist μ).ent := by unfold FinDist.H; rw [resampDist_map_union μ]

theorem gilmer_transfer {n : ℕ} (μ : FinDist (Word n)) {m : ℝ} (hg : golden ≤ m)
    (hm : ∀ i, m ≤ (μ.map (fun x => x i)).p false) :
    m * μ.ent ≤ golden * (unionDist μ).ent := by
  have hsum_e : ∑ i : Fin n, e_site μ i = μ.ent := by
    have h := FinDist.H_word_chain_rule μ (id : Word n → Word n)
    simpa [e_site, FinDist.H, FinDist.map_id] using h.symm
  have hsum_u := independent_union_chain μ
  have hgold : 0 ≤ golden := by linarith [golden_bounds.1]
  calc m * μ.ent = ∑ i : Fin n, m * e_site μ i := by rw [← Finset.mul_sum, hsum_e]
       _ ≤ ∑ i : Fin n, golden * u_site μ i := by
         refine Finset.sum_le_sum fun i _ => ?_
         exact (mul_le_mul_of_nonneg_right (hm i) (FinDist.Hcond_nonneg _ _ _)).trans
           (independent_coordinate μ i (hg.trans (hm i)))
       _ ≤ golden * (unionDist μ).ent := by
         rw [← Finset.mul_sum]
         exact mul_le_mul_of_nonneg_left hsum_u hgold

end FranklUnionClosedEntropy
