/-
Adapted from Jing Qian's single-stage posterior resampling proof.
Copyright (c) 2026 Jing Qian. Released under the MIT license in LICENSE.
See the accompanying report for changes to the parameters and certificates.
-/
import FranklUnionClosedEntropy.FucForecast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace FranklUnionClosedEntropy

variable {n : ℕ}

lemma j_site_le_low (μ : FinDist (Word n)) (i : Fin n) :
    j_site μ i ≤ v_site μ i + 2 * (2 * e_site μ i - u_site μ i) := by
  have hZ_pt : ∀ ω : Quad n,
      ((statePair (quadWord ω i).1).1 || (statePair (quadWord ω i).1).2) = (ω.1 i || ω.2.1 i) := by
    intro ω; simp [quadWord, statePair_pairState]
  have hsplit : j_site μ i = v_site μ i +
      (resampDist μ).Hcond (fun ω => quadWord ω i)
        (fun ω => (ω.1 i || ω.2.1 i, pastQuad i ω)) := by
    unfold j_site v_site
    have h := FinDist.Hcond_split_comp (resampDist μ) (fun ω => quadWord ω i)
      (fun p => (statePair p.1).1 || (statePair p.1).2) (pastQuad i)
    simpa only [hZ_pt] using h
  rw [hsplit]
  have hsub : (resampDist μ).Hcond (fun ω => quadWord ω i)
      (fun ω => (ω.1 i || ω.2.1 i, pastQuad i ω)) ≤
      (resampDist μ).Hcond (fun ω => (quadWord ω i).1)
        (fun ω => (ω.1 i || ω.2.1 i, pastQuad i ω)) +
      (resampDist μ).Hcond (fun ω => (quadWord ω i).2)
        (fun ω => (ω.1 i || ω.2.1 i, pastQuad i ω)) :=
    FinDist.Hcond_pair_le (resampDist μ) (fun ω => (quadWord ω i).1)
      (fun ω => (quadWord ω i).2) (fun ω => (ω.1 i || ω.2.1 i, pastQuad i ω))
  have hret1_drop : (resampDist μ).Hcond (fun ω => (quadWord ω i).1)
      (fun ω => (ω.1 i || ω.2.1 i, pastQuad i ω)) ≤
      (resampDist μ).Hcond (fun ω => (quadWord ω i).1)
        (fun ω => (ω.1 i || ω.2.1 i, pastRet1 i ω)) := by
    let φ : Bool × (Fin n → Fin 4 × Fin 4) → Bool × (Word n × Word n) :=
      fun p => (p.1, ((extractPasts i p.2).1, (extractPasts i p.2).2.1))
    have hcomp : (fun ω : Quad n => (ω.1 i || ω.2.1 i, pastRet1 i ω)) =
        fun ω => φ (ω.1 i || ω.2.1 i, pastQuad i ω) := by
      funext ω; simp only [φ, pastRet1_from_pastQuad]
    rw [hcomp]
    exact FinDist.Hcond_le_Hcond_comp _ _ _ φ
  have hret2_eq_Z : (resampDist μ).Hcond (fun ω => (quadWord ω i).2)
      (fun ω => (ω.1 i || ω.2.1 i, pastQuad i ω)) =
      (resampDist μ).Hcond (fun ω => (quadWord ω i).2)
        (fun ω => (ω.2.2.1 i || ω.2.2.2 i, pastQuad i ω)) := by
    unfold FinDist.Hcond FinDist.H
    have hsup1 : (resampDist μ).map (fun ω => ((quadWord ω i).2, (ω.1 i || ω.2.1 i, pastQuad i ω))) =
        (resampDist μ).map (fun ω => ((quadWord ω i).2, (ω.2.2.1 i || ω.2.2.2 i, pastQuad i ω))) := by
      refine FinDist.map_eq_of_support _ fun ω hω => ?_
      have hcompat := congrFun (resampDist_support_compat μ hω) i
      simp only [bitOr] at hcompat
      simp [hcompat]
    have hsup2 : (resampDist μ).map (fun ω => (ω.1 i || ω.2.1 i, pastQuad i ω)) =
        (resampDist μ).map (fun ω => (ω.2.2.1 i || ω.2.2.2 i, pastQuad i ω)) := by
      refine FinDist.map_eq_of_support _ fun ω hω => ?_
      have hcompat := congrFun (resampDist_support_compat μ hω) i
      simp only [bitOr] at hcompat
      simp [hcompat]
    rw [hsup1, hsup2]
  have hret2_drop : (resampDist μ).Hcond (fun ω => (quadWord ω i).2)
      (fun ω => (ω.2.2.1 i || ω.2.2.2 i, pastQuad i ω)) ≤
      (resampDist μ).Hcond (fun ω => (quadWord ω i).2)
        (fun ω => (ω.2.2.1 i || ω.2.2.2 i, pastRet2 i ω)) := by
    let φ : Bool × (Fin n → Fin 4 × Fin 4) → Bool × (Word n × Word n) :=
      fun p => (p.1, ((extractPasts i p.2).2.2.1, (extractPasts i p.2).2.2.2))
    have hcomp : (fun ω : Quad n => (ω.2.2.1 i || ω.2.2.2 i, pastRet2 i ω)) =
        fun ω => φ (ω.2.2.1 i || ω.2.2.2 i, pastQuad i ω) := by
      funext ω; simp only [φ, pastRet2_from_pastQuad]
    rw [hcomp]
    exact FinDist.Hcond_le_Hcond_comp _ _ _ φ
  have hprod_term : (μ.prod μ).Hcond (fun p => pairState (p.1 i) (p.2 i))
      (fun p => (p.1 i || p.2 i, (FinDist.prefMask i.val p.1, FinDist.prefMask i.val p.2))) =
      2 * e_site μ i - u_site μ i := by
    have hsplit_p := FinDist.Hcond_split_comp (μ.prod μ)
      (fun p => pairState (p.1 i) (p.2 i))
      (fun s => (statePair s).1 || (statePair s).2)
      (fun p => (FinDist.prefMask i.val p.1, FinDist.prefMask i.val p.2))
    have hZ_p : ∀ p : Word n × Word n,
        ((statePair (pairState (p.1 i) (p.2 i))).1 || (statePair (pairState (p.1 i) (p.2 i))).2) =
          (p.1 i || p.2 i) := fun p => by simp [statePair_pairState]
    simp only [hZ_p] at hsplit_p
    have hu_p : (μ.prod μ).Hcond (fun p => p.1 i || p.2 i)
        (fun p => (FinDist.prefMask i.val p.1, FinDist.prefMask i.val p.2)) = u_site μ i := by
      unfold u_site
      rw [← resampDist_map_ret1 μ, FinDist.Hcond_map]
      rfl
    have h2e : (μ.prod μ).Hcond (fun p => pairState (p.1 i) (p.2 i))
        (fun p => (FinDist.prefMask i.val p.1, FinDist.prefMask i.val p.2)) = 2 * e_site μ i := by
      have heq_s : (μ.prod μ).Hcond (fun p => pairState (p.1 i) (p.2 i))
          (fun p => (FinDist.prefMask i.val p.1, FinDist.prefMask i.val p.2)) =
          (μ.prod μ).Hcond (fun p => (p.1 i, p.2 i))
          (fun p => (FinDist.prefMask i.val p.1, FinDist.prefMask i.val p.2)) := by
        unfold FinDist.Hcond
        congr 1
        have h := FinDist.H_eq_of_equiv (μ.prod μ)
          (fun p => ((p.1 i, p.2 i), (FinDist.prefMask i.val p.1, FinDist.prefMask i.val p.2)))
          (Equiv.prodCongr pairStateEquiv (Equiv.refl _))
        simpa [pairStateEquiv] using h
      rw [heq_s]
      unfold FinDist.Hcond FinDist.H e_site
      have hm1 : (μ.prod μ).map (fun p => ((p.1 i, p.2 i),
          (FinDist.prefMask i.val p.1, FinDist.prefMask i.val p.2))) =
          ((μ.map (fun x => (x i, FinDist.prefMask i.val x))).prod
           (μ.map (fun x => (x i, FinDist.prefMask i.val x)))).map
            (fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))) := by
        ext ⟨⟨b1, b2⟩, ⟨u1, u2⟩⟩
        simp only [FinDist.map, FinDist.prod, Fintype.sum_prod_type]
        have hsum1 : ∑ a1 : Bool, ∑ a2 : Word n, ∑ b1' : Bool, ∑ b2' : Word n,
            (if ((a1, b1'), (a2, b2')) = ((b1, b2), (u1, u2)) then
              (∑ x : Word n, if (x i, FinDist.prefMask i.val x) = (a1, a2) then μ.p x else 0) *
              (∑ y : Word n, if (y i, FinDist.prefMask i.val y) = (b1', b2') then μ.p y else 0)
            else 0) =
            (∑ x : Word n, if (x i, FinDist.prefMask i.val x) = (b1, u1) then μ.p x else 0) *
            (∑ y : Word n, if (y i, FinDist.prefMask i.val y) = (b2, u2) then μ.p y else 0) := by
          have hs : ∀ a1 a2 b1' b2',
              (if ((a1, b1'), (a2, b2')) = ((b1, b2), (u1, u2)) then
                (∑ x : Word n, if (x i, FinDist.prefMask i.val x) = (a1, a2) then μ.p x else 0) *
                (∑ y : Word n, if (y i, FinDist.prefMask i.val y) = (b1', b2') then μ.p y else 0)
              else 0) =
              if a1 = b1 then if a2 = u1 then if b1' = b2 then if b2' = u2 then
                (∑ x : Word n, if (x i, FinDist.prefMask i.val x) = (b1, u1) then μ.p x else 0) *
                (∑ y : Word n, if (y i, FinDist.prefMask i.val y) = (b2, u2) then μ.p y else 0)
              else 0 else 0 else 0 else 0 := by
            intro a1 a2 b1' b2'
            by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = u1 <;>
            by_cases h3 : b1' = b2 <;> by_cases h4 : b2' = u2
            · subst h1; subst h2; subst h3; subst h4; simp
            · simp [h1, h2, h3, h4]
            · simp [h1, h2, h3, h4]
            · simp [h1, h2, h3, h4]
            · simp [h1, h2, h3, h4]
            · simp [h1, h2, h3, h4]
            · simp [h1, h2, h3, h4]
            · simp [h1, h2, h3, h4]
            · simp [h1, h2, h3, h4]
            · simp [h1, h2, h3, h4]
            · simp [h1, h2, h3, h4]
            · simp [h1, h2, h3, h4]
            · simp [h1, h2, h3, h4]
            · simp [h1, h2, h3, h4]
            · simp [h1, h2, h3, h4]
            · simp [h1, h2, h3, h4]
          simp_rw [hs]
          simp [Finset.sum_ite_eq']
        rw [hsum1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases h1 : x i = b1 ∧ FinDist.prefMask i.val x = u1 <;>
        by_cases h2 : y i = b2 ∧ FinDist.prefMask i.val y = u2
        · simp [h1.1, h1.2, h2.1, h2.2]
        · simp only [Prod.mk.injEq]; simp [h1, h2]
        · simp only [Prod.mk.injEq]; simp [h1, h2]
        · simp only [Prod.mk.injEq]; simp [h1, h2]; tauto
      have hm2 : (μ.prod μ).map (fun p => (FinDist.prefMask i.val p.1, FinDist.prefMask i.val p.2)) =
          (μ.map (FinDist.prefMask i.val)).prod (μ.map (FinDist.prefMask i.val)) := by
        ext ⟨u1, u2⟩
        simp only [FinDist.map, FinDist.prod, Fintype.sum_prod_type]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases h1 : FinDist.prefMask i.val x = u1 <;>
        by_cases h2 : FinDist.prefMask i.val y = u2 <;>
          simp [h1, h2]
      let eSwap : ((Bool × Word n) × (Bool × Word n)) ≃ ((Bool × Bool) × (Word n × Word n)) :=
        { toFun := fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))
          invFun := fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))
          left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
      rw [hm1, hm2]
      have hent_swap : (((μ.map (fun x => (x i, FinDist.prefMask i.val x))).prod
          (μ.map (fun x => (x i, FinDist.prefMask i.val x)))).map eSwap).ent =
          ((μ.map (fun x => (x i, FinDist.prefMask i.val x))).prod
          (μ.map (fun x => (x i, FinDist.prefMask i.val x)))).ent :=
        FinDist.ent_map_of_equiv _ eSwap
      change (((μ.map (fun x => (x i, FinDist.prefMask i.val x))).prod
          (μ.map (fun x => (x i, FinDist.prefMask i.val x)))).map eSwap).ent - _ = _
      rw [hent_swap, FinDist.ent_prod, FinDist.ent_prod]
      unfold FinDist.Hcond FinDist.H
      ring
    linarith
  have hr1 : (resampDist μ).Hcond (fun ω => (quadWord ω i).1)
      (fun ω => (ω.1 i || ω.2.1 i, pastRet1 i ω)) = 2 * e_site μ i - u_site μ i := by
    rw [← hprod_term, ← resampDist_map_ret1 μ, FinDist.Hcond_map]
    rfl
  have hr2 : (resampDist μ).Hcond (fun ω => (quadWord ω i).2)
      (fun ω => (ω.2.2.1 i || ω.2.2.2 i, pastRet2 i ω)) = 2 * e_site μ i - u_site μ i := by
    rw [← hprod_term, ← resampDist_map_ret2 μ, FinDist.Hcond_map]
    rfl
  linarith

lemma w_site_eq_sum_W_table (μ : FinDist (Word n)) (i : Fin n) :
    w_site μ i = ∑ f : Fin n → Fin 4 × Fin 4,
      if hf : 0 < ((resampDist μ).map (pastQuad i)).p f then
        ((resampDist μ).map (pastQuad i)).p f *
          W_table (FinDist.condDist (resampDist μ) (fun ω => quadWord ω i) (pastQuad i) f hf)
      else 0 := by
  unfold w_site W_table
  have h1 : ∀ k : Fin 4,
      (resampDist μ).Hcond (fun ω => crossBit k (quadWord ω i).1 (quadWord ω i).2) (pastQuad i) =
      ∑ f : Fin n → Fin 4 × Fin 4,
        if hf : 0 < ((resampDist μ).map (pastQuad i)).p f then
          ((resampDist μ).map (pastQuad i)).p f *
            (FinDist.condDist (resampDist μ) (fun ω => quadWord ω i) (pastQuad i) f hf).H
              (fun p => crossBit k p.1 p.2)
        else 0 := by
    intro k
    rw [FinDist.Hcond_eq_sum_condDist]
    refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs with hf
    · congr 1
      unfold FinDist.H
      congr 1
      ext b
      simp only [FinDist.map, FinDist.condDist]
      have hite_div : ∀ p : Fin 4 × Fin 4,
          (if crossBit k p.1 p.2 = b then
            (∑ ω : Quad n, if (quadWord ω i, pastQuad i ω) = (p, f) then (resampDist μ).p ω else 0) /
              ∑ ω : Quad n, if pastQuad i ω = f then (resampDist μ).p ω else 0
          else 0) =
          (if crossBit k p.1 p.2 = b then
            ∑ ω : Quad n, if (quadWord ω i, pastQuad i ω) = (p, f) then (resampDist μ).p ω else 0
          else 0) /
          ∑ ω : Quad n, if pastQuad i ω = f then (resampDist μ).p ω else 0 := by
        intro p; split_ifs <;> simp
      simp_rw [hite_div, ← Finset.sum_div]
      congr 1
      have hpush : ∀ p : Fin 4 × Fin 4,
          (if crossBit k p.1 p.2 = b then
            ∑ ω : Quad n, if (quadWord ω i, pastQuad i ω) = (p, f) then (resampDist μ).p ω else 0
          else 0) =
          ∑ ω : Quad n, if crossBit k p.1 p.2 = b then
            (if (quadWord ω i, pastQuad i ω) = (p, f) then (resampDist μ).p ω else 0)
          else 0 := by
        intro p; split_ifs <;> simp
      simp_rw [hpush]
      rw [Finset.sum_comm]
      symm
      refine Finset.sum_congr rfl fun ω _ => ?_
      calc ∑ p : Fin 4 × Fin 4,
            (if crossBit k p.1 p.2 = b then
              (if (quadWord ω i, pastQuad i ω) = (p, f) then (resampDist μ).p ω else 0)
            else 0)
          = ∑ p : Fin 4 × Fin 4,
              if quadWord ω i = p then
                (if crossBit k p.1 p.2 = b ∧ pastQuad i ω = f then (resampDist μ).p ω else 0)
              else 0 := Finset.sum_congr rfl fun p _ => by
                simp only [Prod.mk.injEq]; split_ifs <;> first | rfl | (exfalso; tauto)
        _ = if crossBit k (quadWord ω i).1 (quadWord ω i).2 = b ∧ pastQuad i ω = f then
              (resampDist μ).p ω else 0 := by simp
        _ = if (crossBit k (quadWord ω i).1 (quadWord ω i).2, pastQuad i ω) = (b, f) then
              (resampDist μ).p ω else 0 := by simp only [Prod.mk.injEq]
    · rfl
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  split_ifs with hf
  · rw [← Finset.mul_sum]; ring
  · simp

lemma v_site_eq_sum_binEnt_zero (μ : FinDist (Word n)) (i : Fin n) :
    v_site μ i = ∑ f : Fin n → Fin 4 × Fin 4,
      if hf : 0 < ((resampDist μ).map (pastQuad i)).p f then
        ((resampDist μ).map (pastQuad i)).p f *
          binEnt ((FinDist.condDist (resampDist μ) (fun ω => quadWord ω i) (pastQuad i) f hf).p (0, 0))
      else 0 := by
  unfold v_site
  rw [FinDist.Hcond_eq_sum_condDist]
  refine Finset.sum_congr rfl fun f _ => ?_
  split_ifs with hf
  · rw [FinDist.ent_bool]
    congr 2
    simp only [FinDist.condDist]
    congr 1
    simp only [FinDist.map]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hp : (resampDist μ).p ω = 0
    · simp [hp]
    · have hpos : 0 < (resampDist μ).p ω := lt_of_le_of_ne ((resampDist μ).nonneg ω) (Ne.symm hp)
      have hcompat := congrFun (resampDist_support_compat μ hpos) i
      simp only [bitOr] at hcompat
      have hiff : (ω.1 i || ω.2.1 i) = false ↔ quadWord ω i = (0, 0) := by
        simp only [quadWord, Prod.mk.injEq, ← pairState_or_eq_false, hcompat, and_self]
      simp only [Prod.mk.injEq, hiff]
  · rfl

lemma condDist_quadWord_compat (μ : FinDist (Word n)) (i : Fin n)
    (f : Fin n → Fin 4 × Fin 4) (hf : 0 < ((resampDist μ).map (pastQuad i)).p f)
    {p : Fin 4 × Fin 4} (hnc : isCompat p.1 p.2 = false) :
    (FinDist.condDist (resampDist μ) (fun ω => quadWord ω i) (pastQuad i) f hf).p p = 0 := by
  simp only [FinDist.condDist]
  have hnum : ((resampDist μ).map (fun ω => (quadWord ω i, pastQuad i ω))).p (p, f) = 0 := by
    simp only [FinDist.map]
    refine Finset.sum_eq_zero fun ω _ => ?_
    split_ifs with h
    · by_contra hne
      have hpos : 0 < (resampDist μ).p ω := lt_of_le_of_ne ((resampDist μ).nonneg ω) (Ne.symm hne)
      have hcompat := congrFun (resampDist_support_compat μ hpos) i
      simp only [bitOr] at hcompat
      have hc : isCompat (quadWord ω i).1 (quadWord ω i).2 = true :=
        (isCompat_pairState _ _ _ _).mpr hcompat
      rw [(Prod.mk.inj h).1] at hc
      rw [hnc] at hc
      exact Bool.false_ne_true hc
    · rfl
  rw [hnum, zero_div]

end FranklUnionClosedEntropy
