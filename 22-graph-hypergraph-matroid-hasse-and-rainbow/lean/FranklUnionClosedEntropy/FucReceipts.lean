/-
Adapted from Jing Qian's single-stage posterior resampling proof.
Copyright (c) 2026 Jing Qian. Released under the MIT license in LICENSE.
See the accompanying report for changes to the parameters and certificates.
-/
import FranklUnionClosedEntropy.FucResampling

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace FranklUnionClosedEntropy

variable {n : ℕ}

theorem resampDist_ent (μ : FinDist (Word n)) :
    (resampDist μ).ent = 4 * μ.ent - (unionDist μ).ent := by
  have h1 : (resampDist μ).ent =
      ∑ z : Word n, ∑ ω : Quad n,
        if bitOr ω.1 ω.2.1 = z ∧ bitOr ω.2.2.1 ω.2.2.2 = z ∧ 0 < (unionDist μ).p z then
          Real.negMulLog ((μ.p ω.1 * μ.p ω.2.1) * (μ.p ω.2.2.1 * μ.p ω.2.2.2) / (unionDist μ).p z)
        else 0 := by
    unfold FinDist.ent
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hterm : ∀ z : Word n,
        (if bitOr ω.1 ω.2.1 = z ∧ bitOr ω.2.2.1 ω.2.2.2 = z ∧ 0 < (unionDist μ).p z then
          Real.negMulLog ((μ.p ω.1 * μ.p ω.2.1) * (μ.p ω.2.2.1 * μ.p ω.2.2.2) / (unionDist μ).p z)
        else 0) =
        if z = bitOr ω.1 ω.2.1 then Real.negMulLog ((resampDist μ).p ω) else 0 := by
      intro z
      by_cases hz : z = bitOr ω.1 ω.2.1
      · subst hz
        simp only [resampDist, ↓reduceIte, true_and, eq_comm]
        split_ifs <;> simp
      · have hz' : ¬ bitOr ω.1 ω.2.1 = z := fun h => hz h.symm
        simp [hz, hz']
    simp_rw [hterm]; simp
  rw [h1]
  have hfib : ∀ z : Word n,
      (∑ ω : Quad n, if bitOr ω.1 ω.2.1 = z ∧ bitOr ω.2.2.1 ω.2.2.2 = z ∧ 0 < (unionDist μ).p z then
        Real.negMulLog ((μ.p ω.1 * μ.p ω.2.1) * (μ.p ω.2.2.1 * μ.p ω.2.2.2) / (unionDist μ).p z)
      else 0) =
      2 * (∑ x : Word n, ∑ y : Word n, if bitOr x y = z then Real.negMulLog (μ.p x * μ.p y) else 0) -
        Real.negMulLog ((unionDist μ).p z) := by
    intro z
    by_cases hz : 0 < (unionDist μ).p z
    · simp only [hz, and_true]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      set q := (unionDist μ).p z
      have hq_ne : q ≠ 0 := hz.ne'
      have hexp : ∀ x₁ y₁ x₂ y₂ : Word n,
          (if bitOr x₁ y₁ = z ∧ bitOr x₂ y₂ = z then
            Real.negMulLog ((μ.p x₁ * μ.p y₁) * (μ.p x₂ * μ.p y₂) / q) else 0) =
          (if bitOr x₁ y₁ = z then Real.negMulLog (μ.p x₁ * μ.p y₁) else 0) *
            ((if bitOr x₂ y₂ = z then μ.p x₂ * μ.p y₂ else 0) / q) +
          ((if bitOr x₁ y₁ = z then μ.p x₁ * μ.p y₁ else 0) / q) *
            (if bitOr x₂ y₂ = z then Real.negMulLog (μ.p x₂ * μ.p y₂) else 0) +
          (if bitOr x₁ y₁ = z then μ.p x₁ * μ.p y₁ else 0) *
            ((if bitOr x₂ y₂ = z then μ.p x₂ * μ.p y₂ else 0) / q) * Real.log q := by
        intro x₁ y₁ x₂ y₂
        by_cases h12 : bitOr x₁ y₁ = z ∧ bitOr x₂ y₂ = z
        · simp only [h12.1, h12.2, and_self, ↓reduceIte]
          set p1 := μ.p x₁ * μ.p y₁
          set p2 := μ.p x₂ * μ.p y₂
          by_cases hp1 : p1 = 0
          · simp [hp1]
          · by_cases hp2 : p2 = 0
            · simp [hp2]
            · have hp12 : p1 * p2 ≠ 0 := mul_ne_zero hp1 hp2
              simp only [Real.negMulLog]
              rw [Real.log_div hp12 hq_ne, Real.log_mul hp1 hp2]
              field_simp [hq_ne]; ring
        · by_cases h1' : bitOr x₁ y₁ = z
          · have h2' : ¬ bitOr x₂ y₂ = z := fun h2 => h12 ⟨h1', h2⟩
            simp [h1', h2']
          · simp [h1']
      simp_rw [hexp, Finset.sum_add_distrib]
      have hA : ∑ x₁ : Word n, ∑ y₁ : Word n, ∑ x₂ : Word n, ∑ y₂ : Word n,
          (if bitOr x₁ y₁ = z then Real.negMulLog (μ.p x₁ * μ.p y₁) else 0) *
            ((if bitOr x₂ y₂ = z then μ.p x₂ * μ.p y₂ else 0) / q) =
          ∑ x₁ : Word n, ∑ y₁ : Word n, if bitOr x₁ y₁ = z then Real.negMulLog (μ.p x₁ * μ.p y₁) else 0 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_div, ← unionDist_p]
        change ∑ x₁ : Word n, ∑ y₁ : Word n,
            (if bitOr x₁ y₁ = z then Real.negMulLog (μ.p x₁ * μ.p y₁) else 0) * (q / q) = _
        rw [div_self hq_ne]; simp
      have hB : ∑ x₁ : Word n, ∑ y₁ : Word n, ∑ x₂ : Word n, ∑ y₂ : Word n,
          ((if bitOr x₁ y₁ = z then μ.p x₁ * μ.p y₁ else 0) / q) *
            (if bitOr x₂ y₂ = z then Real.negMulLog (μ.p x₂ * μ.p y₂) else 0) =
          ∑ x₂ : Word n, ∑ y₂ : Word n, if bitOr x₂ y₂ = z then Real.negMulLog (μ.p x₂ * μ.p y₂) else 0 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div, ← unionDist_p]
        change (q / q) * _ = _
        rw [div_self hq_ne, one_mul]
      have hC : ∑ x₁ : Word n, ∑ y₁ : Word n, ∑ x₂ : Word n, ∑ y₂ : Word n,
          (if bitOr x₁ y₁ = z then μ.p x₁ * μ.p y₁ else 0) *
            ((if bitOr x₂ y₂ = z then μ.p x₂ * μ.p y₂ else 0) / q) * Real.log q =
          -Real.negMulLog q := by
        have hmul : ∀ a b : ℝ, a * b * Real.log q = a * (b * Real.log q) := fun a b => by ring
        simp_rw [hmul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div, ← unionDist_p]
        change q * (q / q * Real.log q) = -Real.negMulLog q
        rw [div_self hq_ne, one_mul, Real.negMulLog]; ring
      rw [hA, hB, hC]; ring
    · simp only [hz, and_false, ↓reduceIte, Finset.sum_const_zero]
      have hz0 : (unionDist μ).p z = 0 := le_antisymm (le_of_not_gt hz) ((unionDist μ).nonneg z)
      have hzero : ∀ x y : Word n, bitOr x y = z → μ.p x * μ.p y = 0 := fun x y hxy =>
        prod_eq_zero_of_union_eq_zero μ (by rwa [hxy])
      have hsum0 : ∑ x : Word n, ∑ y : Word n,
          (if bitOr x y = z then Real.negMulLog (μ.p x * μ.p y) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
        split_ifs with hxy
        · simp [hzero x y hxy]
        · rfl
      rw [hsum0, hz0]; simp
  simp_rw [hfib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hprod_sum : ∑ z : Word n, ∑ x : Word n, ∑ y : Word n,
      (if bitOr x y = z then Real.negMulLog (μ.p x * μ.p y) else 0) = (μ.prod μ).ent := by
    rw [Finset.sum_comm]
    have hmid : ∀ x : Word n,
        (∑ z : Word n, ∑ y : Word n, if bitOr x y = z then Real.negMulLog (μ.p x * μ.p y) else 0) =
        ∑ y : Word n, Real.negMulLog (μ.p x * μ.p y) := by
      intro x
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => by simp
    simp_rw [hmid]
    simp only [FinDist.ent, FinDist.prod, Fintype.sum_prod_type]
  rw [hprod_sum, FinDist.ent_prod]
  change 2 * (μ.ent + μ.ent) - (unionDist μ).ent = 4 * μ.ent - (unionDist μ).ent
  ring

def quadWord (ω : Quad n) : Fin n → (Fin 4 × Fin 4) :=
  fun i => (pairState (ω.1 i) (ω.2.1 i), pairState (ω.2.2.1 i) (ω.2.2.2 i))

def pastQuad (i : Fin n) (ω : Quad n) : Fin n → (Fin 4 × Fin 4) :=
  FinDist.prefMask i.val (quadWord ω)

def pastRet1 (i : Fin n) (ω : Quad n) : Word n × Word n :=
  (FinDist.prefMask i.val ω.1, FinDist.prefMask i.val ω.2.1)

def pastRet2 (i : Fin n) (ω : Quad n) : Word n × Word n :=
  (FinDist.prefMask i.val ω.2.2.1, FinDist.prefMask i.val ω.2.2.2)

def extractPasts (i : Fin n) (f : Fin n → (Fin 4 × Fin 4)) : Quad n :=
  (fun j => if j.val < i.val then (statePair (f j).1).1 else false,
   fun j => if j.val < i.val then (statePair (f j).1).2 else false,
   fun j => if j.val < i.val then (statePair (f j).2).1 else false,
   fun j => if j.val < i.val then (statePair (f j).2).2 else false)

lemma extractPasts_pastQuad (i : Fin n) (ω : Quad n) :
    extractPasts i (pastQuad i ω) =
      (FinDist.prefMask i.val ω.1, FinDist.prefMask i.val ω.2.1,
       FinDist.prefMask i.val ω.2.2.1, FinDist.prefMask i.val ω.2.2.2) := by
  refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_)
    (Prod.ext (funext fun j => ?_) (funext fun j => ?_))) <;>
  · simp only [extractPasts, pastQuad, quadWord, FinDist.prefMask]
    split_ifs <;> simp [statePair_pairState]

lemma pastRet1_from_pastQuad (i : Fin n) (ω : Quad n) :
    pastRet1 i ω = ((extractPasts i (pastQuad i ω)).1, (extractPasts i (pastQuad i ω)).2.1) := by
  rw [extractPasts_pastQuad]; rfl

lemma pastRet2_from_pastQuad (i : Fin n) (ω : Quad n) :
    pastRet2 i ω = ((extractPasts i (pastQuad i ω)).2.2.1, (extractPasts i (pastQuad i ω)).2.2.2) := by
  rw [extractPasts_pastQuad]; rfl

noncomputable def e_site (μ : FinDist (Word n)) (i : Fin n) : ℝ :=
  μ.Hcond (fun x => x i) (FinDist.prefMask i.val)

noncomputable def j_site (μ : FinDist (Word n)) (i : Fin n) : ℝ :=
  (resampDist μ).Hcond (fun ω => quadWord ω i) (pastQuad i)

noncomputable def w_site (μ : FinDist (Word n)) (i : Fin n) : ℝ :=
  (1 / 4 : ℝ) * ∑ k : Fin 4,
    (resampDist μ).Hcond (fun ω => crossBit k (quadWord ω i).1 (quadWord ω i).2) (pastQuad i)

noncomputable def u_site (μ : FinDist (Word n)) (i : Fin n) : ℝ :=
  (resampDist μ).Hcond (fun ω => ω.1 i || ω.2.1 i) (pastRet1 i)

noncomputable def v_site (μ : FinDist (Word n)) (i : Fin n) : ℝ :=
  (resampDist μ).Hcond (fun ω => ω.1 i || ω.2.1 i) (pastQuad i)

noncomputable def S_site (μ : FinDist (Word n)) (i : Fin n) : ℝ :=
  w_site μ i - j_site μ i + e_site μ i + u_site μ i

theorem resamp_sum_S_le (μ : FinDist (Word n)) :
    ∑ i : Fin n, S_site μ i ≤
      (resampDist μ).H (crossUnion 0) + 2 * (unionDist μ).ent - 3 * μ.ent := by
  have hsum_e : ∑ i : Fin n, e_site μ i = μ.ent := by
    have h := FinDist.H_word_chain_rule μ (id : Word n → Word n)
    simpa [e_site, FinDist.H, FinDist.map_id] using h.symm
  have hsum_j : ∑ i : Fin n, j_site μ i = 4 * μ.ent - (unionDist μ).ent := by
    have hchain := FinDist.H_word_chain_rule (resampDist μ) (quadWord (n := n))
    have hinj : Function.Injective (quadWord (n := n)) := by
      intro ω₁ ω₂ h
      have hcoord : ∀ i : Fin n,
          (ω₁.1 i = ω₂.1 i) ∧ (ω₁.2.1 i = ω₂.2.1 i) ∧
          (ω₁.2.2.1 i = ω₂.2.2.1 i) ∧ (ω₁.2.2.2 i = ω₂.2.2.2 i) := by
        intro i
        have hi := congrFun h i
        simp only [quadWord, Prod.mk.injEq] at hi
        have h1 := congrArg statePair hi.1
        have h2 := congrArg statePair hi.2
        simp only [statePair_pairState, Prod.mk.injEq] at h1 h2
        exact ⟨h1.1, h1.2, h2.1, h2.2⟩
      cases ω₁ with | mk a₁ r₁ => cases r₁ with | mk b₁ r₂ => cases r₂ with | mk c₁ d₁ =>
      cases ω₂ with | mk a₂ r₁' => cases r₁' with | mk b₂ r₂' => cases r₂' with | mk c₂ d₂ =>
      simp only [Prod.mk.injEq]
      refine ⟨funext fun i => (hcoord i).1, funext fun i => (hcoord i).2.1,
              funext fun i => (hcoord i).2.2.1, funext fun i => (hcoord i).2.2.2⟩
    have hH : (resampDist μ).H (quadWord (n := n)) = (resampDist μ).ent :=
      FinDist.ent_map_of_injective (resampDist μ) hinj
    rw [← resampDist_ent μ, ← hH]
    exact hchain.symm
  have hsum_w : ∑ i : Fin n, w_site μ i ≤ (resampDist μ).H (crossUnion 0) := by
    have hw_le : ∀ i : Fin n, ∀ k : Fin 4,
        (resampDist μ).Hcond (fun ω => crossBit k (quadWord ω i).1 (quadWord ω i).2) (pastQuad i) ≤
        (resampDist μ).Hcond (fun ω => crossUnion k ω i) (fun ω => FinDist.prefMask i.val (crossUnion k ω)) := by
      intro i k
      have hbit : (fun ω : Quad n => crossBit k (quadWord ω i).1 (quadWord ω i).2) =
          (fun ω : Quad n => crossUnion k ω i) := by
        funext ω
        fin_cases k <;> simp [quadWord, crossUnion, bitOr, crossBit_pairState]
      rw [hbit]
      let φ : (Fin n → Fin 4 × Fin 4) → Word n :=
        fun f j => if j.val < i.val then crossBit k (f j).1 (f j).2 else false
      have hcomp : (fun ω : Quad n => FinDist.prefMask i.val (crossUnion k ω)) =
          fun ω => φ (pastQuad i ω) := by
        funext ω j
        simp only [φ, pastQuad, FinDist.prefMask, quadWord]
        split_ifs
        · fin_cases k <;> simp [crossUnion, bitOr, crossBit_pairState]
        · rfl
      rw [hcomp]
      exact FinDist.Hcond_le_Hcond_comp (resampDist μ) _ (pastQuad i) φ
    have hsum_k : ∀ k : Fin 4,
        ∑ i : Fin n, (resampDist μ).Hcond (fun ω => crossBit k (quadWord ω i).1 (quadWord ω i).2) (pastQuad i) ≤
        (resampDist μ).H (crossUnion 0) := by
      intro k
      calc ∑ i : Fin n, (resampDist μ).Hcond (fun ω => crossBit k (quadWord ω i).1 (quadWord ω i).2) (pastQuad i)
          ≤ ∑ i : Fin n, (resampDist μ).Hcond (fun ω => crossUnion k ω i)
              (fun ω => FinDist.prefMask i.val (crossUnion k ω)) :=
            Finset.sum_le_sum fun i _ => hw_le i k
        _ = (resampDist μ).H (crossUnion k) := (FinDist.H_word_chain_rule (resampDist μ) (crossUnion k)).symm
        _ = (resampDist μ).H (crossUnion 0) := by
            unfold FinDist.H; rw [resampDist_map_crossUnion μ k]
    unfold w_site
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h4 : ∑ k : Fin 4, ∑ i : Fin n,
        (resampDist μ).Hcond (fun ω => crossBit k (quadWord ω i).1 (quadWord ω i).2) (pastQuad i) ≤
        ∑ _k : Fin 4, (resampDist μ).H (crossUnion 0) :=
      Finset.sum_le_sum fun k _ => hsum_k k
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h4
    linarith
  have hsum_u : ∑ i : Fin n, u_site μ i ≤ (unionDist μ).ent := by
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
  unfold S_site
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith

end FranklUnionClosedEntropy
