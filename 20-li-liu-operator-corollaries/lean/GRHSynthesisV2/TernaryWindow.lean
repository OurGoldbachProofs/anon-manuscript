module

/- The integration over centres adapts GRHPillars.OscWeight (Apache-2.0).
   Here local control also proves global square integrability. -/
public import GRHSynthesis.TernaryProfile

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

namespace GRHSynthesisV2.Ternary
noncomputable section
open GRHPillars GRHPillars.Sharp GRHPillars.Me MeasureTheory Set
open scoped Classical

/-- Integrate the unit-window bounds in the centre variable. -/
theorem window_average {A b : ℝ → ℂ} {g l : ℝ → ℝ} (hA : Integrable A) (hc : Continuous b)
    (hg : Integrable g)
    (hl : ∀ a : ℝ, (∫ t in Icc (a-1/2) (a+1/2), ‖b t‖^2) ≤ l a)
    (hm : ∀ a : ℝ, ∃ c : ℝ, c^2 * l a ≤ g a ∧
      ∀ t ∈ Icc (a-1/2) (a+1/2), ‖A t‖ ≤ c * ‖b t‖) :
    MemLp A 2 ∧ (∫ t, ‖A t‖^2) ≤ ∫ a, g a := by
  let f := fun t : ℝ => ‖A t‖^2
  let J := fun a : ℝ => Icc (a-1/2) (a+1/2)
  let F := fun (a t : ℝ) => (J a).indicator f t
  have hn (a t : ℝ) : 0 ≤ F a t := indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hf : AEStronglyMeasurable f volume := hA.aestronglyMeasurable.norm.pow 2
  have hme : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume) := by
    have hset : MeasurableSet {x : ℝ × ℝ | x.2 ∈ J x.1} :=
      (measurableSet_le (measurable_fst.sub_const _) measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.add_const _))
    exact hf.comp_snd.indicator hset
  have hloc (a : ℝ) : Integrable (F a) ∧ (∫ t, F a t) ≤ g a := by
    obtain ⟨c,hc',ht⟩ := hm a
    have hb : Integrable (fun t => c^2 * ‖b t‖^2) (volume.restrict (J a)) :=
      (hc.norm.pow 2).integrableOn_Icc.const_mul _
    have hw (t : ℝ) (ht' : t ∈ J a) : f t ≤ c^2 * ‖b t‖^2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (ht t ht') 2
    have hi : IntegrableOn f (J a) := by
      refine hb.mono' hf.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht'
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f t from sq_nonneg _)]
      exact hw t ht'
    refine ⟨(integrable_indicator_iff measurableSet_Icc).mpr hi,?_⟩
    unfold F
    rw [integral_indicator measurableSet_Icc]
    refine (setIntegral_mono_on hi hb measurableSet_Icc hw).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hl a) (sq_nonneg c)).trans hc'
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine (integrable_prod_iff hme).mpr
      ⟨ae_of_all _ (fun a => (hloc a).1), hg.mono' hme.norm.integral_prod_right' ?_⟩
    filter_upwards with a
    simp only [Function.uncurry,Real.norm_eq_abs,abs_of_nonneg (hn _ _),
      abs_of_nonneg (integral_nonneg (f := F a) (show 0 ≤ F a from hn a))]
    exact (hloc a).2
  have hrev (t : ℝ) : (∫ a, F a t) = f t := by
    have he : (fun a => F a t) = (J t).indicator (fun _ => f t) := by
      funext a
      have hm' : t ∈ J a ↔ a ∈ J t := by
        simp only [J,mem_Icc]
        constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
      by_cases h : t ∈ J a
      · exact (indicator_of_mem h f).trans (indicator_of_mem (hm'.mp h) (fun _ => f t)).symm
      · exact (indicator_of_notMem h f).trans (indicator_of_notMem (hm'.not.mp h) (fun _ => f t)).symm
    rw [he, integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc,
      show t+1/2-(t-1/2) = 1 by ring,max_eq_left zero_le_one,one_smul]
  constructor
  · apply (memLp_two_iff_integrable_sq_norm hA.aestronglyMeasurable).mpr
    have H := hi.integral_prod_right
    simpa only [Function.uncurry,hrev] using H
  · have H := integral_mono hi.integral_prod_left hg (fun a => (hloc a).2)
    change (∫ a, ∫ t, F a t) ≤ _ at H
    rw [integral_integral_swap hi] at H
    simpa only [hrev] using H

variable {X T : ℝ} {q : ℕ} [NeZero q]

/-- The logarithm costs a sixteenth power of the relative height outside the band. -/
theorem window_log (hx : 100 ≤ X) (hL : 61 ≤ L X) (hT : 11 ≤ T)
    (htq : ((q:ℝ)*(2+T))^2 ≤ 1000 * X) {a u : ℝ} (hu : 1 ≤ u)
    (ha : 2+|a| ≤ 3/2*(2+T)*u) :
    Real.log (2^22 * (q:ℝ) * (2+|a|)) ≤ 81/100 * L X * u^(1/16:ℝ) := by
  have hX : 0 < X := by linarith
  have hpos : 0 < 2+T := by linarith
  have hq : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_neZero q
  have hu0 : 0 < u := by linarith
  have h : (2^22 * (q:ℝ) * (2+|a|))^2 ≤ 2^54 * (3*X) * u^2 := by
    calc
      _ ≤ (2^22 * (q:ℝ) * (3/2*(2+T)*u))^2 := by gcongr
      _ = 2^44 * (3/2)^2 * ((q:ℝ)*(2+T))^2 * u^2 := by ring
      _ ≤ 2^44 * (3/2)^2 * (1000 * X) * u^2 := by gcongr
      _ ≤ _ := by linarith only [show 0 ≤ X*u^2 by positivity]
  have he := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at he
  push_cast at he
  have hv := Real.log_le_sub_one_of_pos (show 0 < u^(1/16:ℝ) by positivity)
  rw [Real.log_rpow hu0] at hv
  have hm := mul_nonneg (sub_nonneg.mpr hL)
    (sub_nonneg.mpr (Real.one_le_rpow hu (show (0:ℝ) ≤ 1/16 by norm_num)))
  unfold L at *
  have hn : 1 ≤ u^(1/16:ℝ) := Real.one_le_rpow hu (by norm_num)
  have h1 : Real.log (2 ^ 22 * (q:ℝ) * (2+|a|)) ≤ 81 / 100 * Real.log (3 * X) + Real.log u := by
    have hb : 54 * Real.log 2 ≤ 62/100 * Real.log (3*X) := by
      linarith only [hL,Real.log_two_lt_d9]
    calc
      _ ≤ (54 * Real.log 2 + Real.log (3*X) + 2*Real.log u) / 2 := by
        rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
        exact he
      _ ≤ _ := by linarith only [hb]
  linarith only [h1,hm,hv,hn]

theorem window_sq (hx : 100 ≤ X) (hL : 61 ≤ L X) (hT : 11 ≤ T)
    (htq : ((q:ℝ)*(2+T))^2 ≤ 1000 * X) {a u : ℝ} (hu : 1 ≤ u)
    (ha : 2+|a| ≤ 3/2*(2+T)*u) :
    (101/100*21/20)^2 * (35 * L X * Real.log (2^22 * (q:ℝ) * (2+|a|))^2) ≤
      43/100 * L X^4 * u^(1/8:ℝ) := by
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast Nat.pos_of_neZero q
  have hl : 0 ≤ Real.log (2^22 * (q:ℝ) * (2+|a|)) := Real.log_nonneg (by
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hq)
      (by linarith [abs_nonneg a]))
  have h := pow_le_pow_left₀ hl (window_log hx hL hT htq hu ha) 2
  have hp : 0 < L X := by linarith
  rw [mul_pow,← Real.rpow_mul_natCast (zero_le_one.trans hu),show (1/16:ℝ)*(↑(2:ℕ)) = 1/8 by norm_num] at h
  linarith only [mul_le_mul_of_nonneg_left h hp.le,
    mul_le_mul_of_nonneg_right hL (show 0 ≤ L X^3 * u^(1/8:ℝ) by positivity),
    show 0 ≤ L X^3 * u^(1/8:ℝ) by positivity]

def windowTail (R M : ℝ) : ℝ → ℝ :=
  (Ioi R).indicator (fun a => (M / R^(1/8:ℝ)) * a^(-15/8:ℝ))

lemma windowTail_int {R : ℝ} (hR : 0 < R) (M : ℝ) :
    Integrable (windowTail R M) ∧ (∫ a, windowTail R M a) = (8/7)*M/R := by
  have he : (-15/8:ℝ) < -1 := by norm_num
  constructor
  · exact (integrable_indicator_iff measurableSet_Ioi).mpr
      ((integrableOn_Ioi_rpow_of_lt he hR).const_mul _)
  · rw [windowTail, integral_indicator measurableSet_Ioi, integral_const_mul,
      integral_Ioi_rpow_of_lt he hR, show (-15/8:ℝ) + 1 = 1/8 - 1 by norm_num,
      Real.rpow_sub_one hR.ne']
    field_simp
    ring

lemma windowTail_nonneg {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M) (a : ℝ) :
    0 ≤ windowTail R M a := by
  apply Set.indicator_nonneg
  intro t ht
  have := hR.trans (mem_Ioi.mp ht)
  positivity

theorem outside_window (hx : 100 ≤ X) (hL : 61 ≤ L X) (hT : 11 ≤ T)
    (htq : ((q:ℝ)*(2+T))^2 ≤ 1000 * X) {b : ℝ → ℂ} (hc : Continuous b)
    (hi : Integrable (spec X b))
    (hl : ∀ a : ℝ, (∫ t in Icc (a-1/2) (a+1/2), ‖b t‖^2) ≤
      35 * L X * Real.log (2^22 * (q:ℝ) * (2+|a|))^2) :
    let A := spec X b
    let F := (Icc (-T) T).indicator A
    MemLp (A-F) 2 ∧ (∫ t, ‖(A-F) t‖^2) ≤ 109/100 * L X^4 / T := by
  intro A F
  let R := T-1/2
  let M := 43/100 * L X^4
  have hR : 0 < R := by unfold R; linarith
  have hM : 0 ≤ M := by unfold M; positivity
  have hT0 : 0 < T := by linarith
  obtain ⟨hg,he⟩ := windowTail_int hR M
  have hb : Integrable (A-F) := hi.sub (hi.indicator measurableSet_Icc)
  have h := window_average hb hc (hg.add hg.comp_neg) hl
  have hw : (∫ t, (windowTail R M + fun a => windowTail R M (-a)) t) ≤ 109/100 * L X^4 / T := by
    simp only [Pi.add_apply]
    rw [integral_add hg hg.comp_neg, integral_neg_eq_self (windowTail R M), he,
      ← add_div, div_le_div_iff₀ hR hT0]
    unfold M R
    linarith only [mul_le_mul_of_nonneg_right hT (show 0 ≤ L X^4 by positivity),
      show 0 ≤ L X^4 by positivity]
  apply And.imp_right (fun h => h.trans hw) ∘ h
  intro a
  simp only [Pi.add_apply]
  by_cases ha : |a| ≤ R
  · refine ⟨0,?_, ?_⟩
    · simpa using add_nonneg (windowTail_nonneg hR hM a) (windowTail_nonneg hR hM (-a))
    intro t ht
    have hh := abs_le.mp ha
    unfold R at hh
    have hm : t ∈ Icc (-T) T := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    simp [F,indicator_of_mem hm]
  have hr := lt_of_not_ge ha
  have ha0 := hR.trans hr
  refine ⟨(101/100*21/20)/|a|, ?_, ?_⟩
  · have hu : 1 ≤ |a|/R := (one_le_div hR).mpr hr.le
    have hv : 2+|a| ≤ 3/2*(2+T)*(|a|/R) := by
      rw [← mul_div_assoc,le_div_iff₀ hR]
      unfold R at *
      nlinarith only [hr,hT,abs_nonneg a,mul_nonneg hT0.le (abs_nonneg a)]
    have hu' := window_sq hx hL hT htq hu hv
    have ht : windowTail R M |a| ≤ windowTail R M a + windowTail R M (-a) := by
      rcases le_total 0 a with h|h
      · rw [abs_of_nonneg h]
        exact le_add_of_nonneg_right (windowTail_nonneg hR hM _)
      · rw [abs_of_nonpos h]
        exact le_add_of_nonneg_left (windowTail_nonneg hR hM _)
    refine le_trans ?_ ht
    rw [windowTail,indicator_of_mem (mem_Ioi.mpr hr),div_pow,div_mul_eq_mul_div]
    refine (div_le_div_of_nonneg_right hu' (sq_nonneg _)).trans_eq ?_
    rw [Real.div_rpow ha0.le hR.le,show (-15/8 : ℝ) = 1/8-2 by norm_num,
      Real.rpow_sub ha0,Real.rpow_two]
    unfold M
    ring
  · intro t ht
    rw [Pi.sub_apply]
    by_cases ht' : t ∈ Icc (-T) T
    · rw [show F t = A t from indicator_of_mem ht' _,sub_self,norm_zero]
      positivity
    rw [show F t = 0 from indicator_of_notMem ht' _,sub_zero]
    have hat : |a| ≤ |t| + 1/2 := abs_le.mpr
      ⟨by linarith [ht.2,neg_le_abs t],by linarith [ht.1,le_abs_self t]⟩
    have hu : |a| ≤ 21/20 * |t| := by unfold R at hr; linarith
    have hs : |t| ≤ ‖(line X:ℂ)+t*Complex.I‖ := by
      simpa using Complex.abs_im_le_norm ((line X:ℂ)+t*Complex.I)
    have hk := (mul_le_mul_of_nonneg_left hs (norm_nonneg (K X t))).trans
      (GRHCanon.Ternary.kernel hx t)
    change ‖b t * K X t‖ ≤ _
    rw [norm_mul,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [le_div_iff₀ ha0]
    linarith only [hk,mul_le_mul_of_nonneg_left hu (norm_nonneg (K X t))]

theorem window {X T : ℝ} {q : ℕ} [NeZero q] (hx : 100 ≤ X) (hL : 61 ≤ L X) (hT : 11 ≤ T)
    (htq : ((q:ℝ)*(2+T))^2 ≤ 1000 * X) {b : ℝ → ℂ} (hc : Continuous b)
    (hi : Integrable (spec X b))
    (hl : ∀ a : ℝ, (∫ t in Icc (a-1/2) (a+1/2), ‖b t‖^2) ≤
      35 * L X * Real.log (2^22 * (q:ℝ) * (2+|a|))^2) :
    let A := spec X b
    let F := (Icc (-T) T).indicator A
    let D := mult (line X) F
    Integrable D ∧ MemLp D 2 ∧ (∫ t, ‖D t‖^2) ≤ 9/10 * L X^4 * T ∧
    MemLp (A-F) 2 ∧ (∫ t, ‖(A-F) t‖^2) ≤ 109/100 * L X^4 / T := by
  intro A F D
  let J := Icc (-T) T
  have hT0 : 0 < T := by linarith
  have hb (t : ℝ) : ‖mult (line X) A t‖ ≤ 101/100 * ‖b t‖ := by
    rw [mult,show A t = b t * K X t from rfl,norm_mul,norm_mul,mul_assoc,mul_comm (101/100)]
    exact mul_le_mul_of_nonneg_left (GRHCanon.Ternary.kernel hx t) (norm_nonneg _)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.continuousOn (s := J))
  have hu := (GRHCanon.Ternary.low_mass hT0 hi
    (fun t ht => (hb t).trans (mul_le_mul_of_nonneg_left (hC t ht) (by norm_num)))).1
  change Integrable D at hu
  let S := T+1/2
  let M := 43/100 * L X^4
  let g := (Icc (-S) S).indicator (fun _ => M)
  have hg : Integrable g := const_int S M
  have hw : (∫ t, g t) ≤ 9/10 * L X^4 * T := by
    rw [show g = _ from rfl,integral_indicator measurableSet_Icc,setIntegral_const,
      Real.volume_real_Icc,max_eq_left (show 0 ≤ S - -S by unfold S; linarith),smul_eq_mul]
    unfold S M
    linarith only [mul_le_mul_of_nonneg_right hT (show 0 ≤ L X^4 by positivity),
      show 0 ≤ L X^4 by positivity]
  suffices h : MemLp D 2 ∧ (∫ t, ‖D t‖^2) ≤ ∫ a, g a from
    ⟨hu,h.1,h.2.trans hw,outside_window hx hL hT htq hc hi hl⟩
  apply window_average hu hc hg hl
  intro a
  by_cases ha : |a| ≤ S
  · refine ⟨101/100*21/20,?_,?_⟩
    · have hl' := window_sq hx hL hT htq (a := a) (u := 1) le_rfl
        (by unfold S at ha; linarith)
      rw [Real.one_rpow,mul_one] at hl'
      rwa [show g a = M from indicator_of_mem (abs_le.mp ha) _]
    · intro t _
      by_cases ht : t ∈ Icc (-T) T
      · rw [show D t = mult (line X) A t by simp only [D,mult,F,indicator_of_mem ht]]
        exact (hb t).trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))
      · simp only [D,mult,F,indicator_of_notMem ht,zero_mul,norm_zero]
        positivity
  · refine ⟨0,?_,?_⟩
    · have h : a ∉ Icc (-S) S := mt abs_le.mpr ha
      simp [g,indicator_of_notMem h]
    · intro t ht
      have hn : t ∉ Icc (-T) T := by
        intro hm
        apply ha
        unfold S
        exact abs_le.mpr ⟨by linarith [ht.2,hm.1],by linarith [ht.1,hm.2]⟩
      simp [D,mult,F,indicator_of_notMem hn]

end
end GRHSynthesisV2.Ternary
