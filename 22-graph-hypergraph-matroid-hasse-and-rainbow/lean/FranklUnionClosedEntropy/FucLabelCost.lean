/-
Adapted from Jing Qian's single-stage posterior resampling proof.
Copyright (c) 2026 Jing Qian. Released under the MIT license in LICENSE.
See the accompanying report for changes to the parameters and certificates.
-/
import FranklUnionClosedEntropy.FucForecastBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace FranklUnionClosedEntropy

variable {n K : ℕ} (G : GridSpec K) (μ : FinDist (Word n)) (i : Fin n)

lemma liftedDist_Hcond_labels_given_quad :
    (liftedDist G μ i).Hcond (fun x => x.2) (fun x => (quadWord x.1 i, pastQuad i x.1)) =
      4 * (armLabelDist G μ i).Hcond (fun x => x.2.2) (fun x => (x.1, x.2.1)) := by
  rw [FinDist.Hcond_eq_sum_condDist]
  have hmarg : ∀ p : Fin 4 × Fin 4, ∀ f : Fin n → Fin 4 × Fin 4,
      ((liftedDist G μ i).map (fun x => (quadWord x.1 i, pastQuad i x.1))).p (p, f) =
        ((resampDist μ).map (fun ω => (quadWord ω i, pastQuad i ω))).p (p, f) := by
    intro p f
    have := congrArg (fun ν : FinDist (Quad n) =>
      (ν.map (fun ω => (quadWord ω i, pastQuad i ω))).p (p, f)) (liftedDist_map_quad G μ i)
    rw [FinDist.map_comp] at this
    exact this
  let hker_dist : Word n → Bool → FinDist (Fin K) := fun u b =>
    { p := labelKer G μ i u b
      nonneg := labelKer_nonneg G μ i u b
      sum_eq_one := labelKer_sum_one G μ i u b }
  have hcond_prod : ∀ p f (h : 0 < ((liftedDist G μ i).map (fun x => (quadWord x.1 i, pastQuad i x.1))).p (p, f)),
      FinDist.condDist (liftedDist G μ i) (fun x => x.2) (fun x => (quadWord x.1 i, pastQuad i x.1)) (p, f) h =
      (hker_dist (extractPasts i f).1 (statePair p.1).1).prod
        ((hker_dist (extractPasts i f).2.1 (statePair p.1).2).prod
          ((hker_dist (extractPasts i f).2.2.1 (statePair p.2).1).prod
            (hker_dist (extractPasts i f).2.2.2 (statePair p.2).2))) := by
    intro p f h
    ext ⟨k₁, k₂, k₃, k₄⟩
    simp only [FinDist.condDist, FinDist.prod, hker_dist]
    have hnum : ((liftedDist G μ i).map (fun x => (x.2, (quadWord x.1 i, pastQuad i x.1)))).p
        ((k₁, k₂, k₃, k₄), (p, f)) =
        ((liftedDist G μ i).map (fun x => (quadWord x.1 i, pastQuad i x.1))).p (p, f) *
          (labelKer G μ i (extractPasts i f).1 (statePair p.1).1 k₁ *
           (labelKer G μ i (extractPasts i f).2.1 (statePair p.1).2 k₂ *
            (labelKer G μ i (extractPasts i f).2.2.1 (statePair p.2).1 k₃ *
             labelKer G μ i (extractPasts i f).2.2.2 (statePair p.2).2 k₄))) := by
      rw [hmarg p f]
      simp only [FinDist.map, liftedDist, Finset.sum_mul]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hcoll : ∑ k : Fin K × Fin K × Fin K × Fin K,
          (if (k, (quadWord ω i, pastQuad i ω)) = ((k₁, k₂, k₃, k₄), (p, f)) then
            (resampDist μ).p ω *
              labelKer G μ i (FinDist.prefMask i.val ω.1) (ω.1 i) k.1 *
              labelKer G μ i (FinDist.prefMask i.val ω.2.1) (ω.2.1 i) k.2.1 *
              labelKer G μ i (FinDist.prefMask i.val ω.2.2.1) (ω.2.2.1 i) k.2.2.1 *
              labelKer G μ i (FinDist.prefMask i.val ω.2.2.2) (ω.2.2.2 i) k.2.2.2
          else 0) =
          if (quadWord ω i, pastQuad i ω) = (p, f) then
            (resampDist μ).p ω *
              labelKer G μ i (FinDist.prefMask i.val ω.1) (ω.1 i) k₁ *
              labelKer G μ i (FinDist.prefMask i.val ω.2.1) (ω.2.1 i) k₂ *
              labelKer G μ i (FinDist.prefMask i.val ω.2.2.1) (ω.2.2.1 i) k₃ *
              labelKer G μ i (FinDist.prefMask i.val ω.2.2.2) (ω.2.2.2 i) k₄
          else 0 := by
        have hstep : ∀ k : Fin K × Fin K × Fin K × Fin K,
            (if (k, (quadWord ω i, pastQuad i ω)) = ((k₁, k₂, k₃, k₄), (p, f)) then
              (resampDist μ).p ω *
                labelKer G μ i (FinDist.prefMask i.val ω.1) (ω.1 i) k.1 *
                labelKer G μ i (FinDist.prefMask i.val ω.2.1) (ω.2.1 i) k.2.1 *
                labelKer G μ i (FinDist.prefMask i.val ω.2.2.1) (ω.2.2.1 i) k.2.2.1 *
                labelKer G μ i (FinDist.prefMask i.val ω.2.2.2) (ω.2.2.2 i) k.2.2.2
            else 0) =
            if k = (k₁, k₂, k₃, k₄) then
              if (quadWord ω i, pastQuad i ω) = (p, f) then
                (resampDist μ).p ω *
                  labelKer G μ i (FinDist.prefMask i.val ω.1) (ω.1 i) k₁ *
                  labelKer G μ i (FinDist.prefMask i.val ω.2.1) (ω.2.1 i) k₂ *
                  labelKer G μ i (FinDist.prefMask i.val ω.2.2.1) (ω.2.2.1 i) k₃ *
                  labelKer G μ i (FinDist.prefMask i.val ω.2.2.2) (ω.2.2.2 i) k₄
              else 0
            else 0 := by
          intro k
          by_cases hk : k = (k₁, k₂, k₃, k₄)
          · subst hk; simp
          · simp [hk]
        simp_rw [hstep]; simp
      rw [hcoll]
      by_cases hpf : (quadWord ω i, pastQuad i ω) = (p, f)
      · simp only [hpf, ↓reduceIte]
        have hp_eq : quadWord ω i = p := (Prod.mk.inj hpf).1
        have hf_eq : pastQuad i ω = f := (Prod.mk.inj hpf).2
        have hbits1 : statePair p.1 = (ω.1 i, ω.2.1 i) := by
          rw [← hp_eq]; simp [quadWord, statePair_pairState]
        have hbits2 : statePair p.2 = (ω.2.2.1 i, ω.2.2.2 i) := by
          rw [← hp_eq]; simp [quadWord, statePair_pairState]
        have hpasts : extractPasts i f =
            (FinDist.prefMask i.val ω.1, FinDist.prefMask i.val ω.2.1,
             FinDist.prefMask i.val ω.2.2.1, FinDist.prefMask i.val ω.2.2.2) := by
          rw [← hf_eq]; exact extractPasts_pastQuad i ω
        rw [hbits1, hbits2, hpasts]; ring
      · simp [hpf]
    rw [hnum, mul_div_cancel_left₀ _ h.ne']
  have hsum_ent : ∑ pf : (Fin 4 × Fin 4) × (Fin n → Fin 4 × Fin 4),
      (if h : 0 < ((liftedDist G μ i).map (fun x => (quadWord x.1 i, pastQuad i x.1))).p pf then
        ((liftedDist G μ i).map (fun x => (quadWord x.1 i, pastQuad i x.1))).p pf *
          (FinDist.condDist (liftedDist G μ i) (fun x => x.2)
            (fun x => (quadWord x.1 i, pastQuad i x.1)) pf h).ent
      else 0) =
      ∑ ω : Quad n, (resampDist μ).p ω *
        ((hker_dist (FinDist.prefMask i.val ω.1) (ω.1 i)).ent +
         (hker_dist (FinDist.prefMask i.val ω.2.1) (ω.2.1 i)).ent +
         (hker_dist (FinDist.prefMask i.val ω.2.2.1) (ω.2.2.1 i)).ent +
         (hker_dist (FinDist.prefMask i.val ω.2.2.2) (ω.2.2.2 i)).ent) := by
    have hstep1 : ∀ pf : (Fin 4 × Fin 4) × (Fin n → Fin 4 × Fin 4),
        (if h : 0 < ((liftedDist G μ i).map (fun x => (quadWord x.1 i, pastQuad i x.1))).p pf then
          ((liftedDist G μ i).map (fun x => (quadWord x.1 i, pastQuad i x.1))).p pf *
            (FinDist.condDist (liftedDist G μ i) (fun x => x.2)
              (fun x => (quadWord x.1 i, pastQuad i x.1)) pf h).ent
        else 0) =
        ((resampDist μ).map (fun ω => (quadWord ω i, pastQuad i ω))).p pf *
          ((hker_dist (extractPasts i pf.2).1 (statePair pf.1.1).1).ent +
           (hker_dist (extractPasts i pf.2).2.1 (statePair pf.1.1).2).ent +
           (hker_dist (extractPasts i pf.2).2.2.1 (statePair pf.1.2).1).ent +
           (hker_dist (extractPasts i pf.2).2.2.2 (statePair pf.1.2).2).ent) := by
      intro ⟨p, f⟩
      by_cases h : 0 < ((liftedDist G μ i).map (fun x => (quadWord x.1 i, pastQuad i x.1))).p (p, f)
      · simp only [h, ↓reduceDIte]
        rw [hcond_prod p f h, hmarg p f, FinDist.ent_prod, FinDist.ent_prod, FinDist.ent_prod]
        ring
      · simp only [h, ↓reduceDIte]
        have h0 : ((resampDist μ).map (fun ω => (quadWord ω i, pastQuad i ω))).p (p, f) = 0 := by
          rw [← hmarg p f]
          exact le_antisymm (le_of_not_gt h) ((FinDist.map _ _).nonneg _)
        rw [h0, zero_mul]
    simp_rw [hstep1]
    rw [FinDist.sum_map_mul]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [quadWord, statePair_pairState, extractPasts_pastQuad]
  rw [hsum_ent]
  have hsingle : ∀ (proj : Quad n → Word n), (resampDist μ).map proj = μ →
      ∑ ω : Quad n, (resampDist μ).p ω * (hker_dist (FinDist.prefMask i.val (proj ω)) (proj ω i)).ent =
        (armLabelDist G μ i).Hcond (fun x => x.2.2) (fun x => (x.1, x.2.1)) := by
    intro proj hproj
    have h1 : ∑ ω : Quad n, (resampDist μ).p ω * (hker_dist (FinDist.prefMask i.val (proj ω)) (proj ω i)).ent =
        ∑ w : Word n, μ.p w * (hker_dist (FinDist.prefMask i.val w) (w i)).ent := by
      have hm := (FinDist.sum_map_mul (resampDist μ) proj
        (fun w => (hker_dist (FinDist.prefMask i.val w) (w i)).ent)).symm
      rw [hproj] at hm
      exact hm
    rw [h1]
    have h2 : ∑ w : Word n, μ.p w * (hker_dist (FinDist.prefMask i.val w) (w i)).ent =
        ∑ bu : Bool × Word n, (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p bu *
          (hker_dist bu.2 bu.1).ent :=
      (FinDist.sum_map_mul μ (fun w => (w i, FinDist.prefMask i.val w)) (fun bu => (hker_dist bu.2 bu.1).ent)).symm
    rw [h2, FinDist.Hcond_eq_sum_condDist]
    have hm_bu : (armLabelDist G μ i).map (fun x => (x.1, x.2.1)) =
        μ.map (fun w => (w i, FinDist.prefMask i.val w)) := by
      ext ⟨b, u⟩
      change ∑ x : Bool × Word n × Fin K,
          (if (x.1, x.2.1) = (b, u) then (armLabelDist G μ i).p x else 0) = _
      simp only [armLabelDist, Fintype.sum_prod_type]
      have hs : ∀ b' : Bool, ∀ u' : Word n,
          (∑ k : Fin K, if (b', u') = (b, u) then
            (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b', u') * labelKer G μ i u' b' k else 0) =
          if b' = b then if u' = u then
            (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u) else 0 else 0 := by
        intro b' u'; by_cases hb : b' = b <;> by_cases hu : u' = u
        · subst hb; subst hu; simp [← Finset.mul_sum, labelKer_sum_one]
        · simp [hb, hu]
        · simp [hb, hu]
        · simp [hb, hu]
      simp_rw [hs]
      have hs2 : ∀ b' : Bool,
          (∑ u' : Word n, if b' = b then if u' = u then
            (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u) else 0 else 0) =
          if b' = b then (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u) else 0 := by
        intro b'; split_ifs <;> simp
      simp_rw [hs2]; simp
    refine Finset.sum_congr rfl fun ⟨b, u⟩ _ => ?_
    by_cases h : 0 < ((armLabelDist G μ i).map (fun x => (x.1, x.2.1))).p (b, u)
    · simp only [h, ↓reduceDIte]
      have hcd : FinDist.condDist (armLabelDist G μ i) (fun x => x.2.2)
          (fun x => (x.1, x.2.1)) (b, u) h = hker_dist u b := by
        ext k
        simp only [FinDist.condDist, hker_dist, hm_bu]
        have hnum : ((armLabelDist G μ i).map (fun x => (x.2.2, (x.1, x.2.1)))).p (k, (b, u)) =
            (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u) * labelKer G μ i u b k := by
          change ∑ x : Bool × Word n × Fin K,
              (if (x.2.2, (x.1, x.2.1)) = (k, (b, u)) then (armLabelDist G μ i).p x else 0) = _
          simp only [armLabelDist, Fintype.sum_prod_type]
          have hs : ∀ b' u' k',
              (if (k', (b', u')) = (k, (b, u)) then
                (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b', u') * labelKer G μ i u' b' k'
              else 0) =
              if b' = b then if u' = u then if k' = k then
                (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u) * labelKer G μ i u b k
              else 0 else 0 else 0 := by
            intro b' u' k'
            by_cases h1 : b' = b <;> by_cases h2 : u' = u <;> by_cases h3 : k' = k
            · subst h1; subst h2; subst h3; simp
            · simp [h1, h2, h3]
            · simp [h1, h2, h3]
            · simp [h1, h2, h3]
            · simp [h1, h2, h3]
            · simp [h1, h2, h3]
            · simp [h1, h2, h3]
            · simp [h1, h2, h3]
          simp_rw [hs]
          have hs1 : ∀ b' u',
              (∑ k' : Fin K, if b' = b then if u' = u then if k' = k then
                (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u) * labelKer G μ i u b k
              else 0 else 0 else 0) =
              if b' = b then if u' = u then
                (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u) * labelKer G μ i u b k
              else 0 else 0 := by intro b' u'; split_ifs <;> simp
          simp_rw [hs1]
          have hs2 : ∀ b',
              (∑ u' : Word n, if b' = b then if u' = u then
                (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u) * labelKer G μ i u b k
              else 0 else 0) =
              if b' = b then
                (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u) * labelKer G μ i u b k
              else 0 := by intro b'; split_ifs <;> simp
          simp_rw [hs2]; simp
        rw [hnum]
        have hpos : 0 < (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u) := by
          rwa [← hm_bu]
        exact mul_div_cancel_left₀ _ hpos.ne'
      rw [hcd, hm_bu]
    · simp only [h, ↓reduceDIte]
      have h0 : (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u) = 0 := by
        rw [← hm_bu]
        exact le_antisymm (le_of_not_gt h) ((FinDist.map _ _).nonneg _)
      rw [h0, zero_mul]
  have hp1 : (resampDist μ).map (fun ω => ω.1) = μ := by
    calc (resampDist μ).map (fun ω => ω.1)
        = ((resampDist μ).map (fun ω => (ω.1, ω.2.1))).map Prod.fst := by rw [FinDist.map_comp]; rfl
      _ = (μ.prod μ).map Prod.fst := by rw [resampDist_map_ret1]
      _ = μ := FinDist.map_fst_prod μ μ
  have hp2 : (resampDist μ).map (fun ω => ω.2.1) = μ := by
    calc (resampDist μ).map (fun ω => ω.2.1)
        = ((resampDist μ).map (fun ω => (ω.1, ω.2.1))).map Prod.snd := by rw [FinDist.map_comp]; rfl
      _ = (μ.prod μ).map Prod.snd := by rw [resampDist_map_ret1]
      _ = μ := FinDist.map_snd_prod μ μ
  have hp3 : (resampDist μ).map (fun ω => ω.2.2.1) = μ := by
    calc (resampDist μ).map (fun ω => ω.2.2.1)
        = ((resampDist μ).map (fun ω => (ω.2.2.1, ω.2.2.2))).map Prod.fst := by rw [FinDist.map_comp]; rfl
      _ = (μ.prod μ).map Prod.fst := by rw [resampDist_map_ret2]
      _ = μ := FinDist.map_fst_prod μ μ
  have hp4 : (resampDist μ).map (fun ω => ω.2.2.2) = μ := by
    calc (resampDist μ).map (fun ω => ω.2.2.2)
        = ((resampDist μ).map (fun ω => (ω.2.2.1, ω.2.2.2))).map Prod.snd := by rw [FinDist.map_comp]; rfl
      _ = (μ.prod μ).map Prod.snd := by rw [resampDist_map_ret2]
      _ = μ := FinDist.map_snd_prod μ μ
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hsingle _ hp1, hsingle _ hp2, hsingle _ hp3, hsingle _ hp4]
  ring

lemma liftedDist_j_gap :
    j_site μ i - (liftedDist G μ i).Hcond (fun x => quadWord x.1 i) (fun x => (pastQuad i x.1, x.2)) ≤
      4 * (e_site μ i - ∑ k : Fin K, (labelPrior G μ i).p k * binEnt (G.nodes k)) := by
  have hj_lift : j_site μ i = (liftedDist G μ i).Hcond (fun x => quadWord x.1 i) (fun x => pastQuad i x.1) := by
    unfold j_site
    rw [← liftedDist_map_quad G μ i, FinDist.Hcond_map]; rfl
  have hmi : (liftedDist G μ i).Hcond (fun x => quadWord x.1 i) (fun x => pastQuad i x.1) -
      (liftedDist G μ i).Hcond (fun x => quadWord x.1 i) (fun x => (pastQuad i x.1, x.2)) =
      (liftedDist G μ i).Hcond (fun x => x.2) (fun x => pastQuad i x.1) -
      (liftedDist G μ i).Hcond (fun x => x.2) (fun x => (quadWord x.1 i, pastQuad i x.1)) := by
    unfold FinDist.Hcond
    have heq1 : (liftedDist G μ i).H (fun x => (quadWord x.1 i, (pastQuad i x.1, x.2))) =
        (liftedDist G μ i).H (fun x => (x.2, (quadWord x.1 i, pastQuad i x.1))) := by
      let e : ((Fin 4 × Fin 4) × ((Fin n → Fin 4 × Fin 4) × (Fin K × Fin K × Fin K × Fin K))) ≃
              ((Fin K × Fin K × Fin K × Fin K) × ((Fin 4 × Fin 4) × (Fin n → Fin 4 × Fin 4))) :=
        { toFun := fun p => (p.2.2, (p.1, p.2.1))
          invFun := fun q => (q.2.1, (q.2.2, q.1))
          left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
          right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
      exact (FinDist.H_eq_of_equiv _ _ e).symm
    have heq2 : (liftedDist G μ i).H (fun x => (pastQuad i x.1, x.2)) =
        (liftedDist G μ i).H (fun x => (x.2, pastQuad i x.1)) :=
      FinDist.H_swap _ _ _
    rw [heq1, heq2]; ring
  rw [hj_lift, hmi, liftedDist_Hcond_labels_given_quad, ← armLabelDist_mutual_info G μ i]
  have hsub : (liftedDist G μ i).Hcond (fun x => x.2) (fun x => pastQuad i x.1) ≤
      (liftedDist G μ i).Hcond (fun x => x.2.1) (fun x => pastQuad i x.1) +
      (liftedDist G μ i).Hcond (fun x => x.2.2.1) (fun x => pastQuad i x.1) +
      (liftedDist G μ i).Hcond (fun x => x.2.2.2.1) (fun x => pastQuad i x.1) +
      (liftedDist G μ i).Hcond (fun x => x.2.2.2.2) (fun x => pastQuad i x.1) := by
    have h1 := FinDist.Hcond_pair_le (liftedDist G μ i) (fun x => x.2.1) (fun x => x.2.2) (fun x => pastQuad i x.1)
    have h2 := FinDist.Hcond_pair_le (liftedDist G μ i) (fun x => x.2.2.1) (fun x => x.2.2.2) (fun x => pastQuad i x.1)
    have h3 := FinDist.Hcond_pair_le (liftedDist G μ i) (fun x => x.2.2.2.1) (fun x => x.2.2.2.2) (fun x => pastQuad i x.1)
    linarith
  have hd1 : (liftedDist G μ i).Hcond (fun x => x.2.1) (fun x => pastQuad i x.1) ≤
      (armLabelDist G μ i).Hcond (fun x => x.2.2) (fun x => x.2.1) := by
    have hdrop := FinDist.Hcond_le_Hcond_comp (liftedDist G μ i) (fun x => x.2.1)
      (fun x => pastQuad i x.1) (fun f => (extractPasts i f).1)
    simp only [extractPasts_pastQuad] at hdrop
    have hpush : (liftedDist G μ i).Hcond (fun x => x.2.1) (fun x => FinDist.prefMask i.val x.1.1) =
        (armLabelDist G μ i).Hcond (fun x => x.2.2) (fun x => x.2.1) := by
      have hm1 : (liftedDist G μ i).map (fun x => (x.1.1 i, (FinDist.prefMask i.val x.1.1, x.2.1))) =
          armLabelDist G μ i := by
        calc _ = ((liftedDist G μ i).map (fun x =>
                ((x.1.1 i, (FinDist.prefMask i.val x.1.1, x.2.1)),
                 (x.1.2.1 i, (FinDist.prefMask i.val x.1.2.1, x.2.2.1))))).map Prod.fst := by
                rw [FinDist.map_comp]; rfl
          _ = ((armLabelDist G μ i).prod (armLabelDist G μ i)).map Prod.fst := by
                rw [liftedDist_map_ret1]
          _ = armLabelDist G μ i := FinDist.map_fst_prod _ _
      rw [← hm1, FinDist.Hcond_map]; rfl
    linarith
  have hd2 : (liftedDist G μ i).Hcond (fun x => x.2.2.1) (fun x => pastQuad i x.1) ≤
      (armLabelDist G μ i).Hcond (fun x => x.2.2) (fun x => x.2.1) := by
    have hdrop := FinDist.Hcond_le_Hcond_comp (liftedDist G μ i) (fun x => x.2.2.1)
      (fun x => pastQuad i x.1) (fun f => (extractPasts i f).2.1)
    simp only [extractPasts_pastQuad] at hdrop
    have hpush : (liftedDist G μ i).Hcond (fun x => x.2.2.1) (fun x => FinDist.prefMask i.val x.1.2.1) =
        (armLabelDist G μ i).Hcond (fun x => x.2.2) (fun x => x.2.1) := by
      have hm2 : (liftedDist G μ i).map (fun x => (x.1.2.1 i, (FinDist.prefMask i.val x.1.2.1, x.2.2.1))) =
          armLabelDist G μ i := by
        calc _ = ((liftedDist G μ i).map (fun x =>
                ((x.1.1 i, (FinDist.prefMask i.val x.1.1, x.2.1)),
                 (x.1.2.1 i, (FinDist.prefMask i.val x.1.2.1, x.2.2.1))))).map Prod.snd := by
                rw [FinDist.map_comp]; rfl
          _ = ((armLabelDist G μ i).prod (armLabelDist G μ i)).map Prod.snd := by
                rw [liftedDist_map_ret1]
          _ = armLabelDist G μ i := FinDist.map_snd_prod _ _
      rw [← hm2, FinDist.Hcond_map]; rfl
    linarith
  have hd3 : (liftedDist G μ i).Hcond (fun x => x.2.2.2.1) (fun x => pastQuad i x.1) ≤
      (armLabelDist G μ i).Hcond (fun x => x.2.2) (fun x => x.2.1) := by
    have hdrop := FinDist.Hcond_le_Hcond_comp (liftedDist G μ i) (fun x => x.2.2.2.1)
      (fun x => pastQuad i x.1) (fun f => (extractPasts i f).2.2.1)
    simp only [extractPasts_pastQuad] at hdrop
    have hpush : (liftedDist G μ i).Hcond (fun x => x.2.2.2.1) (fun x => FinDist.prefMask i.val x.1.2.2.1) =
        (armLabelDist G μ i).Hcond (fun x => x.2.2) (fun x => x.2.1) := by
      have hm3 : (liftedDist G μ i).map (fun x => (x.1.2.2.1 i, (FinDist.prefMask i.val x.1.2.2.1, x.2.2.2.1))) =
          armLabelDist G μ i := by
        calc _ = ((liftedDist G μ i).map (fun x =>
                ((x.1.2.2.1 i, (FinDist.prefMask i.val x.1.2.2.1, x.2.2.2.1)),
                 (x.1.2.2.2 i, (FinDist.prefMask i.val x.1.2.2.2, x.2.2.2.2))))).map Prod.fst := by
                rw [FinDist.map_comp]; rfl
          _ = ((armLabelDist G μ i).prod (armLabelDist G μ i)).map Prod.fst := by
                rw [liftedDist_map_ret2]
          _ = armLabelDist G μ i := FinDist.map_fst_prod _ _
      rw [← hm3, FinDist.Hcond_map]; rfl
    linarith
  have hd4 : (liftedDist G μ i).Hcond (fun x => x.2.2.2.2) (fun x => pastQuad i x.1) ≤
      (armLabelDist G μ i).Hcond (fun x => x.2.2) (fun x => x.2.1) := by
    have hdrop := FinDist.Hcond_le_Hcond_comp (liftedDist G μ i) (fun x => x.2.2.2.2)
      (fun x => pastQuad i x.1) (fun f => (extractPasts i f).2.2.2)
    simp only [extractPasts_pastQuad] at hdrop
    have hpush : (liftedDist G μ i).Hcond (fun x => x.2.2.2.2) (fun x => FinDist.prefMask i.val x.1.2.2.2) =
        (armLabelDist G μ i).Hcond (fun x => x.2.2) (fun x => x.2.1) := by
      have hm4 : (liftedDist G μ i).map (fun x => (x.1.2.2.2 i, (FinDist.prefMask i.val x.1.2.2.2, x.2.2.2.2))) =
          armLabelDist G μ i := by
        calc _ = ((liftedDist G μ i).map (fun x =>
                ((x.1.2.2.1 i, (FinDist.prefMask i.val x.1.2.2.1, x.2.2.2.1)),
                 (x.1.2.2.2 i, (FinDist.prefMask i.val x.1.2.2.2, x.2.2.2.2))))).map Prod.snd := by
                rw [FinDist.map_comp]; rfl
          _ = ((armLabelDist G μ i).prod (armLabelDist G μ i)).map Prod.snd := by
                rw [liftedDist_map_ret2]
          _ = armLabelDist G μ i := FinDist.map_snd_prod _ _
      rw [← hm4, FinDist.Hcond_map]; rfl
    linarith
  linarith

end FranklUnionClosedEntropy
