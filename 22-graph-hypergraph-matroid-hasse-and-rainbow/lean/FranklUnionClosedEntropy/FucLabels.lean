/-
Adapted from Jing Qian's single-stage posterior resampling proof.
Copyright (c) 2026 Jing Qian. Released under the MIT license in LICENSE.
See the accompanying report for changes to the parameters and certificates.
-/
import FranklUnionClosedEntropy.FucGrid

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace FranklUnionClosedEntropy

variable {n K : ℕ} (G : GridSpec K) (μ : FinDist (Word n)) (i : Fin n)

noncomputable abbrev pastBary (u : Word n) : Fin K → ℝ :=
  G.baryW (omitForecast μ i u) (omitForecast_nonneg μ i u) (omitForecast_le_one μ i u)

noncomputable def labelKer (u : Word n) (b : Bool) (k : Fin K) : ℝ :=
  let π := pastBary G μ i u
  let q := omitForecast μ i u
  match b with
  | false => if 0 < q then π k * G.nodes k / q else π k
  | true  => if q < 1 then π k * (1 - G.nodes k) / (1 - q) else π k

lemma labelKer_nonneg (u : Word n) (b : Bool) (k : Fin K) :
    0 ≤ labelKer G μ i u b k := by
  have hspec := G.baryW_spec (omitForecast_nonneg μ i u) (omitForecast_le_one μ i u)
  cases b
  · simp only [labelKer]
    split_ifs with hq
    · exact div_nonneg (mul_nonneg (hspec.1 k) (G.nodes_nonneg k)) hq.le
    · exact hspec.1 k
  · simp only [labelKer]
    split_ifs with hq
    · exact div_nonneg (mul_nonneg (hspec.1 k) (by linarith [G.nodes_le_one k])) (by linarith)
    · exact hspec.1 k

lemma labelKer_sum_one (u : Word n) (b : Bool) :
    ∑ k : Fin K, labelKer G μ i u b k = 1 := by
  have hspec := G.baryW_spec (omitForecast_nonneg μ i u) (omitForecast_le_one μ i u)
  cases b
  · simp only [labelKer]
    split_ifs with hq
    · rw [← Finset.sum_div]
      change (∑ k : Fin K, pastBary G μ i u k * G.nodes k) / omitForecast μ i u = 1
      rw [hspec.2.2.1, div_self hq.ne']
    · exact hspec.2.1
  · simp only [labelKer]
    split_ifs with hq
    · rw [← Finset.sum_div]
      have h1m : ∑ k : Fin K, pastBary G μ i u k * (1 - G.nodes k) = 1 - omitForecast μ i u := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hspec.2.1, hspec.2.2.1]
      rw [h1m, div_self (by linarith)]
    · exact hspec.2.1

lemma bayes_joint_eq (u : Word n) (b : Bool) (k : Fin K) :
    (μ.map (fun x => (x i, FinDist.prefMask i.val x))).p (b, u) * labelKer G μ i u b k =
      (pastDist μ i).p u * pastBary G μ i u k * (if b then 1 - G.nodes k else G.nodes k) := by
  have hspec := G.baryW_spec (omitForecast_nonneg μ i u) (omitForecast_le_one μ i u)
  by_cases hu : 0 < (pastDist μ i).p u
  · have hsum_b : (μ.map (fun x => (x i, FinDist.prefMask i.val x))).p (false, u) +
        (μ.map (fun x => (x i, FinDist.prefMask i.val x))).p (true, u) = (pastDist μ i).p u := by
      simp only [FinDist.map, pastDist, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hxi : x i = false
      · simp [hxi]
      · have hxt : x i = true := Bool.eq_true_of_not_eq_false hxi
        simp [hxt]
    have hpf : (μ.map (fun x => (x i, FinDist.prefMask i.val x))).p (false, u) =
        (pastDist μ i).p u * omitForecast μ i u := by
      unfold omitForecast
      split_ifs
      simp only [FinDist.condDist, pastDist]
      exact (mul_div_cancel₀ _ hu.ne').symm
    have hpt : (μ.map (fun x => (x i, FinDist.prefMask i.val x))).p (true, u) =
        (pastDist μ i).p u * (1 - omitForecast μ i u) := by linarith
    cases b
    · rw [hpf]
      simp only [labelKer, Bool.false_eq_true, ↓reduceIte]
      split_ifs with hq
      · field_simp [hq.ne']
      · have hq0 : omitForecast μ i u = 0 :=
          le_antisymm (le_of_not_gt hq) (omitForecast_nonneg μ i u)
        rw [hq0, mul_zero, zero_mul]
        have hzero : pastBary G μ i u k * G.nodes k = 0 := by
          have hsum0 : ∑ k' : Fin K, pastBary G μ i u k' * G.nodes k' = 0 := by
            rw [hspec.2.2.1, hq0]
          have hle : pastBary G μ i u k * G.nodes k ≤ 0 := by
            rw [← hsum0]
            exact Finset.single_le_sum
              (fun k' _ => mul_nonneg (hspec.1 k') (G.nodes_nonneg k')) (Finset.mem_univ k)
          linarith [mul_nonneg (hspec.1 k) (G.nodes_nonneg k)]
        rw [mul_assoc, hzero, mul_zero]
    · rw [hpt]
      simp only [labelKer, ↓reduceIte]
      split_ifs with hq
      · have h1q : 1 - omitForecast μ i u ≠ 0 := by linarith
        field_simp [h1q]
      · have hq1 : omitForecast μ i u = 1 :=
          le_antisymm (omitForecast_le_one μ i u) (le_of_not_gt hq)
        rw [hq1, sub_self, mul_zero, zero_mul]
        have hzero : pastBary G μ i u k * (1 - G.nodes k) = 0 := by
          have hsum0 : ∑ k' : Fin K, pastBary G μ i u k' * (1 - G.nodes k') = 0 := by
            simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
            rw [hspec.2.1, hspec.2.2.1, hq1, sub_self]
          have hle : pastBary G μ i u k * (1 - G.nodes k) ≤ 0 := by
            rw [← hsum0]
            exact Finset.single_le_sum (f := fun k' => pastBary G μ i u k' * (1 - G.nodes k'))
              (fun k' _ => mul_nonneg (hspec.1 k') (by linarith [G.nodes_le_one k']))
              (Finset.mem_univ k)
          have hnn : 0 ≤ pastBary G μ i u k * (1 - G.nodes k) :=
            mul_nonneg (hspec.1 k) (by linarith [G.nodes_le_one k])
          linarith
        rw [mul_assoc, hzero, mul_zero]
  · have hu0 : (pastDist μ i).p u = 0 := le_antisymm (le_of_not_gt hu) ((pastDist μ i).nonneg u)
    have hbu0 : (μ.map (fun x => (x i, FinDist.prefMask i.val x))).p (b, u) = 0 := by
      have hle : (μ.map (fun x => (x i, FinDist.prefMask i.val x))).p (b, u) ≤ (pastDist μ i).p u := by
        simp only [FinDist.map, pastDist]
        refine Finset.sum_le_sum fun x _ => ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (Prod.mk.inj h1).2 h2
        · exact μ.nonneg x
        · exact le_rfl
      linarith [(μ.map (fun x => (x i, FinDist.prefMask i.val x))).nonneg (b, u)]
    rw [hbu0, hu0, zero_mul, zero_mul, zero_mul]

noncomputable def armLabelDist : FinDist (Bool × Word n × Fin K) where
  p x := (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (x.1, x.2.1) *
    labelKer G μ i x.2.1 x.1 x.2.2
  nonneg x := mul_nonneg ((μ.map _).nonneg _) (labelKer_nonneg G μ i _ _ _)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, labelKer_sum_one, mul_one]
    rw [← Fintype.sum_prod_type]
    exact (μ.map _).sum_eq_one

noncomputable def labelPrior : FinDist (Fin K) :=
  (armLabelDist G μ i).map (fun x => x.2.2)

lemma labelPrior_p (k : Fin K) :
    (labelPrior G μ i).p k = ∑ u : Word n, (pastDist μ i).p u * pastBary G μ i u k := by
  change ∑ x : Bool × Word n × Fin K,
      (if x.2.2 = k then (armLabelDist G μ i).p x else 0) = _
  simp only [armLabelDist, Fintype.sum_prod_type]
  have h1 : ∀ b : Bool, ∀ u : Word n,
      (∑ k' : Fin K, if k' = k then
        (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u) * labelKer G μ i u b k'
      else 0) =
      (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u) * labelKer G μ i u b k := by
    intro b u; simp
  simp_rw [h1, bayes_joint_eq, Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => by simp; ring

lemma labelPrior_mean :
    ∑ k : Fin K, (labelPrior G μ i).p k * G.nodes k = (μ.map (fun x => x i)).p false := by
  simp_rw [labelPrior_p, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ u : Word n,
      ∑ k : Fin K, (pastDist μ i).p u * pastBary G μ i u k * G.nodes k =
      (pastDist μ i).p u * omitForecast μ i u := by
    intro u
    have hmul : ∀ k : Fin K, (pastDist μ i).p u * pastBary G μ i u k * G.nodes k =
        (pastDist μ i).p u * (pastBary G μ i u k * G.nodes k) := fun k => by ring
    simp_rw [hmul, ← Finset.mul_sum]
    rw [(G.baryW_spec (omitForecast_nonneg μ i u) (omitForecast_le_one μ i u)).2.2.1]
  simp_rw [hinner]
  exact mean_omitForecast μ i

lemma labelPrior_ent_gap :
    let e' := ∑ k : Fin K, (labelPrior G μ i).p k * binEnt (G.nodes k)
    0 ≤ e_site μ i - e' ∧ e_site μ i - e' ≤ ∑ k : Fin K, (labelPrior G μ i).p k * G.err k := by
  dsimp only
  rw [e_site_eq_sum_binEnt]
  have he' : ∑ k : Fin K, (labelPrior G μ i).p k * binEnt (G.nodes k) =
      ∑ u : Word n, (pastDist μ i).p u * ∑ k : Fin K, pastBary G μ i u k * binEnt (G.nodes k) := by
    simp_rw [labelPrior_p, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have herr : ∑ k : Fin K, (labelPrior G μ i).p k * G.err k =
      ∑ u : Word n, (pastDist μ i).p u * ∑ k : Fin K, pastBary G μ i u k * G.err k := by
    simp_rw [labelPrior_p, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [he', herr, ← Finset.sum_sub_distrib]
  constructor
  · refine Finset.sum_nonneg fun u _ => ?_
    rw [← mul_sub]
    exact mul_nonneg ((pastDist μ i).nonneg u)
      (G.baryW_spec (omitForecast_nonneg μ i u) (omitForecast_le_one μ i u)).2.2.2.1
  · refine Finset.sum_le_sum fun u _ => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left
      (G.baryW_spec (omitForecast_nonneg μ i u) (omitForecast_le_one μ i u)).2.2.2.2
      ((pastDist μ i).nonneg u)

lemma armLabelDist_Hcond_bit_given_past_label :
    (armLabelDist G μ i).Hcond (fun x => x.1) (fun x => x.2) =
      ∑ k : Fin K, (labelPrior G μ i).p k * binEnt (G.nodes k) := by
  rw [FinDist.Hcond_eq_sum_condDist, Fintype.sum_prod_type]
  have hmarg : ∀ u : Word n, ∀ k : Fin K,
      ((armLabelDist G μ i).map (fun x => x.2)).p (u, k) =
        (pastDist μ i).p u * pastBary G μ i u k := by
    intro u k
    change ∑ x : Bool × Word n × Fin K, (if x.2 = (u, k) then (armLabelDist G μ i).p x else 0) = _
    simp only [armLabelDist, Fintype.sum_prod_type]
    have h1 : ∀ b : Bool, ∀ u' : Word n,
        (∑ k' : Fin K, if (u', k') = (u, k) then
          (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u') * labelKer G μ i u' b k'
        else 0) =
        if u' = u then (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u) * labelKer G μ i u b k
        else 0 := by
      intro b u'
      by_cases hu : u' = u
      · subst hu; simp
      · simp [hu]
    simp_rw [h1]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, bayes_joint_eq, Fintype.sum_bool]
    simp; ring
  have hjoint_false : ∀ u : Word n, ∀ k : Fin K,
      ((armLabelDist G μ i).map (fun x => (x.1, x.2))).p (false, (u, k)) =
        (pastDist μ i).p u * pastBary G μ i u k * G.nodes k := by
    intro u k
    have hm : (armLabelDist G μ i).map (fun x => (x.1, x.2)) = armLabelDist G μ i :=
      FinDist.map_id _
    rw [hm]
    simpa [armLabelDist] using bayes_joint_eq G μ i u false k
  have hterm : ∀ u : Word n, ∀ k : Fin K,
      (if h : 0 < ((armLabelDist G μ i).map (fun x => x.2)).p (u, k) then
        ((armLabelDist G μ i).map (fun x => x.2)).p (u, k) *
          (FinDist.condDist (armLabelDist G μ i) (fun x => x.1) (fun x => x.2) (u, k) h).ent
      else 0) =
      (pastDist μ i).p u * pastBary G μ i u k * binEnt (G.nodes k) := by
    intro u k
    by_cases h : 0 < ((armLabelDist G μ i).map (fun x => x.2)).p (u, k)
    · simp only [h, ↓reduceDIte, FinDist.ent_bool]
      refine congrArg₂ (· * ·) (hmarg u k) (congrArg binEnt ?_)
      simp only [FinDist.condDist, hjoint_false u k, hmarg u k]
      have hp_pos : 0 < (pastDist μ i).p u * pastBary G μ i u k := by rwa [← hmarg u k]
      exact mul_div_cancel_left₀ (G.nodes k) hp_pos.ne'
    · simp only [h, ↓reduceDIte]
      have h0 : (pastDist μ i).p u * pastBary G μ i u k = 0 := by
        rw [← hmarg u k]
        exact le_antisymm (le_of_not_gt h) ((FinDist.map _ _).nonneg _)
      rw [h0, zero_mul]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [labelPrior_p, Finset.sum_mul]

lemma armLabelDist_mutual_info :
    (armLabelDist G μ i).Hcond (fun x => x.2.2) (fun x => x.2.1) -
    (armLabelDist G μ i).Hcond (fun x => x.2.2) (fun x => (x.1, x.2.1)) =
      e_site μ i - ∑ k : Fin K, (labelPrior G μ i).p k * binEnt (G.nodes k) := by
  have hm_bu : (armLabelDist G μ i).map (fun x => (x.1, x.2.1)) =
      μ.map (fun w => (w i, FinDist.prefMask i.val w)) := by
    ext ⟨b, u⟩
    change ∑ x : Bool × Word n × Fin K,
        (if (x.1, x.2.1) = (b, u) then (armLabelDist G μ i).p x else 0) = _
    simp only [armLabelDist, Fintype.sum_prod_type]
    have h1 : ∀ b' : Bool, ∀ u' : Word n,
        (∑ k : Fin K, if (b', u') = (b, u) then
          (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b', u') * labelKer G μ i u' b' k
        else 0) =
        if b' = b then if u' = u then
          (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u) * ∑ k : Fin K, labelKer G μ i u b k
        else 0 else 0 := by
      intro b' u'
      by_cases hb : b' = b <;> by_cases hu : u' = u
      · subst hb; subst hu; simp [← Finset.mul_sum]
      · simp [hb, hu]
      · simp [hb, hu]
      · simp [hb, hu]
    simp_rw [h1, labelKer_sum_one, mul_one]
    have h2 : ∀ b' : Bool,
        (∑ u' : Word n, if b' = b then if u' = u then
          (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u) else 0 else 0) =
        if b' = b then (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u) else 0 := by
      intro b'; split_ifs <;> simp
    simp_rw [h2]; simp
  have he_eq : (armLabelDist G μ i).Hcond (fun x => x.1) (fun x => x.2.1) = e_site μ i := by
    unfold e_site FinDist.Hcond FinDist.H
    have hm_u : (armLabelDist G μ i).map (fun x => x.2.1) = μ.map (FinDist.prefMask i.val) := by
      calc (armLabelDist G μ i).map (fun x => x.2.1)
          = ((armLabelDist G μ i).map (fun x => (x.1, x.2.1))).map Prod.snd := by
              rw [FinDist.map_comp]; rfl
        _ = (μ.map (fun w => (w i, FinDist.prefMask i.val w))).map Prod.snd := by rw [hm_bu]
        _ = μ.map (FinDist.prefMask i.val) := by rw [FinDist.map_comp]; rfl
    rw [hm_bu, hm_u]
  rw [← he_eq, ← armLabelDist_Hcond_bit_given_past_label G μ i]
  unfold FinDist.Hcond
  have heq1 : (armLabelDist G μ i).H (fun x => (x.2.2, x.2.1)) =
      (armLabelDist G μ i).H (fun x => x.2) :=
    (FinDist.H_eq_of_equiv (armLabelDist G μ i) (fun x => x.2) (Equiv.prodComm _ _))
  have heq2 : (armLabelDist G μ i).H (fun x => (x.2.2, (x.1, x.2.1))) =
      (armLabelDist G μ i).H (fun x => (x.1, x.2)) := by
    let e : (Bool × (Word n × Fin K)) ≃ (Fin K × (Bool × Word n)) :=
      { toFun := fun p => (p.2.2, (p.1, p.2.1))
        invFun := fun q => (q.2.1, (q.2.2, q.1))
        left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    exact FinDist.H_eq_of_equiv (armLabelDist G μ i) (fun x => (x.1, x.2)) e
  rw [heq1, heq2]; ring

end FranklUnionClosedEntropy
