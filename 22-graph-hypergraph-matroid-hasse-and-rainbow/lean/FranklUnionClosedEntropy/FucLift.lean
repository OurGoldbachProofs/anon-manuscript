/-
Adapted from Jing Qian's single-stage posterior resampling proof.
Copyright (c) 2026 Jing Qian. Released under the MIT license in LICENSE.
See the accompanying report for changes to the parameters and certificates.
-/
import FranklUnionClosedEntropy.FucLabels

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace FranklUnionClosedEntropy

variable {n K : ℕ} (G : GridSpec K) (μ : FinDist (Word n)) (i : Fin n)

noncomputable def liftedDist : FinDist (Quad n × (Fin K × Fin K × Fin K × Fin K)) where
  p x :=
    (resampDist μ).p x.1 *
    labelKer G μ i (FinDist.prefMask i.val x.1.1) (x.1.1 i) x.2.1 *
    labelKer G μ i (FinDist.prefMask i.val x.1.2.1) (x.1.2.1 i) x.2.2.1 *
    labelKer G μ i (FinDist.prefMask i.val x.1.2.2.1) (x.1.2.2.1 i) x.2.2.2.1 *
    labelKer G μ i (FinDist.prefMask i.val x.1.2.2.2) (x.1.2.2.2 i) x.2.2.2.2
  nonneg x :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ((resampDist μ).nonneg x.1)
      (labelKer_nonneg G μ i _ _ _)) (labelKer_nonneg G μ i _ _ _))
      (labelKer_nonneg G μ i _ _ _)) (labelKer_nonneg G μ i _ _ _)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ ω : Quad n,
        ∑ k : Fin K × Fin K × Fin K × Fin K,
          (resampDist μ).p ω *
            labelKer G μ i (FinDist.prefMask i.val ω.1) (ω.1 i) k.1 *
            labelKer G μ i (FinDist.prefMask i.val ω.2.1) (ω.2.1 i) k.2.1 *
            labelKer G μ i (FinDist.prefMask i.val ω.2.2.1) (ω.2.2.1 i) k.2.2.1 *
            labelKer G μ i (FinDist.prefMask i.val ω.2.2.2) (ω.2.2.2 i) k.2.2.2 =
        (resampDist μ).p ω := by
      intro ω
      simp only [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, labelKer_sum_one, mul_one]
      simp_rw [← Finset.mul_sum, labelKer_sum_one, mul_one]
      simp_rw [← Finset.mul_sum, labelKer_sum_one, mul_one]
      rw [← Finset.mul_sum, labelKer_sum_one, mul_one]
    simp_rw [hinner]
    exact (resampDist μ).sum_eq_one

lemma liftedDist_map_quad : (liftedDist G μ i).map Prod.fst = resampDist μ := by
  ext ω
  change ∑ x : Quad n × (Fin K × Fin K × Fin K × Fin K),
      (if x.1 = ω then (liftedDist G μ i).p x else 0) = _
  rw [Fintype.sum_prod_type]
  have h1 : ∀ ω' : Quad n,
      (∑ k : Fin K × Fin K × Fin K × Fin K,
        if ω' = ω then (liftedDist G μ i).p (ω', k) else 0) =
      if ω' = ω then (resampDist μ).p ω' else 0 := by
    intro ω'
    simp only [liftedDist, Fintype.sum_prod_type]
    split_ifs
    · simp_rw [← Finset.mul_sum, labelKer_sum_one, mul_one]
      simp_rw [← Finset.mul_sum, labelKer_sum_one, mul_one]
      simp_rw [← Finset.mul_sum, labelKer_sum_one, mul_one]
      rw [← Finset.mul_sum, labelKer_sum_one, mul_one]
    · simp
  simp_rw [h1]; simp

lemma liftedDist_map_ret1 :
    (liftedDist G μ i).map (fun x =>
      ((x.1.1 i, (FinDist.prefMask i.val x.1.1, x.2.1)),
       (x.1.2.1 i, (FinDist.prefMask i.val x.1.2.1, x.2.2.1)))) =
    (armLabelDist G μ i).prod (armLabelDist G μ i) := by
  ext ⟨⟨b1, ⟨u1, k1⟩⟩, ⟨b2, ⟨u2, k2⟩⟩⟩
  change ∑ x : Quad n × (Fin K × Fin K × Fin K × Fin K),
      (if ((x.1.1 i, (FinDist.prefMask i.val x.1.1, x.2.1)),
           (x.1.2.1 i, (FinDist.prefMask i.val x.1.2.1, x.2.2.1))) =
          ((b1, (u1, k1)), (b2, (u2, k2))) then (liftedDist G μ i).p x else 0) =
      (armLabelDist G μ i).p (b1, (u1, k1)) * (armLabelDist G μ i).p (b2, (u2, k2))
  simp only [liftedDist, armLabelDist]
  rw [Fintype.sum_prod_type]
  have hsumK : ∀ ω : Quad n,
      (∑ k : Fin K × Fin K × Fin K × Fin K,
        if ((ω.1 i, FinDist.prefMask i.val ω.1, k.1), (ω.2.1 i, FinDist.prefMask i.val ω.2.1, k.2.1)) =
           ((b1, u1, k1), (b2, u2, k2)) then
          (resampDist μ).p ω *
            labelKer G μ i (FinDist.prefMask i.val ω.1) (ω.1 i) k.1 *
            labelKer G μ i (FinDist.prefMask i.val ω.2.1) (ω.2.1 i) k.2.1 *
            labelKer G μ i (FinDist.prefMask i.val ω.2.2.1) (ω.2.2.1 i) k.2.2.1 *
            labelKer G μ i (FinDist.prefMask i.val ω.2.2.2) (ω.2.2.2 i) k.2.2.2
        else 0) =
      if (ω.1 i, FinDist.prefMask i.val ω.1) = (b1, u1) ∧
         (ω.2.1 i, FinDist.prefMask i.val ω.2.1) = (b2, u2) then
        (resampDist μ).p ω * labelKer G μ i u1 b1 k1 * labelKer G μ i u2 b2 k2
      else 0 := by
    intro ω
    simp only [Fintype.sum_prod_type]
    by_cases h12 : (ω.1 i, FinDist.prefMask i.val ω.1) = (b1, u1) ∧
                   (ω.2.1 i, FinDist.prefMask i.val ω.2.1) = (b2, u2)
    · rcases h12 with ⟨h1, h2⟩
      have hb1 : ω.1 i = b1 := (Prod.mk.inj h1).1
      have hu1 : FinDist.prefMask i.val ω.1 = u1 := (Prod.mk.inj h1).2
      have hb2 : ω.2.1 i = b2 := (Prod.mk.inj h2).1
      have hu2 : FinDist.prefMask i.val ω.2.1 = u2 := (Prod.mk.inj h2).2
      simp only [hb1, hu1, hb2, hu2, and_self, ↓reduceIte]
      have hstep : ∀ a b c d : Fin K,
          (if ((b1, u1, a), (b2, u2, b)) = ((b1, u1, k1), (b2, u2, k2)) then
            (resampDist μ).p ω * labelKer G μ i u1 b1 a * labelKer G μ i u2 b2 b *
              labelKer G μ i (FinDist.prefMask i.val ω.2.2.1) (ω.2.2.1 i) c *
              labelKer G μ i (FinDist.prefMask i.val ω.2.2.2) (ω.2.2.2 i) d
          else 0) =
          if a = k1 then if b = k2 then
            (resampDist μ).p ω * labelKer G μ i u1 b1 k1 * labelKer G μ i u2 b2 k2 *
              labelKer G μ i (FinDist.prefMask i.val ω.2.2.1) (ω.2.2.1 i) c *
              labelKer G μ i (FinDist.prefMask i.val ω.2.2.2) (ω.2.2.2 i) d
          else 0 else 0 := by
        intro a b c d
        by_cases ha : a = k1 <;> by_cases hb' : b = k2
        · subst ha; subst hb'; simp
        · simp [ha, hb']
        · simp [ha, hb']
        · simp [ha, hb']
      simp_rw [hstep]
      have hcoll : ∀ a b : Fin K,
          (∑ c : Fin K, ∑ d : Fin K, if a = k1 then if b = k2 then
            (resampDist μ).p ω * labelKer G μ i u1 b1 k1 * labelKer G μ i u2 b2 k2 *
              labelKer G μ i (FinDist.prefMask i.val ω.2.2.1) (ω.2.2.1 i) c *
              labelKer G μ i (FinDist.prefMask i.val ω.2.2.2) (ω.2.2.2 i) d
          else 0 else 0) =
          if a = k1 then if b = k2 then
            (resampDist μ).p ω * labelKer G μ i u1 b1 k1 * labelKer G μ i u2 b2 k2
          else 0 else 0 := by
        intro a b
        split_ifs
        · simp_rw [← Finset.mul_sum, labelKer_sum_one, mul_one]
          rw [← Finset.mul_sum, labelKer_sum_one, mul_one]
        · simp
        · simp
      simp_rw [hcoll]
      have hcoll2 : ∀ a : Fin K,
          (∑ b : Fin K, if a = k1 then if b = k2 then
            (resampDist μ).p ω * labelKer G μ i u1 b1 k1 * labelKer G μ i u2 b2 k2
          else 0 else 0) =
          if a = k1 then (resampDist μ).p ω * labelKer G μ i u1 b1 k1 * labelKer G μ i u2 b2 k2
          else 0 := by intro a; split_ifs <;> simp
      simp_rw [hcoll2]; simp
    · simp only [h12, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
        Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
      split_ifs with heq
      · exfalso; apply h12
        simp only [Prod.mk.injEq] at heq
        exact ⟨Prod.ext heq.1.1 heq.1.2.1, Prod.ext heq.2.1 heq.2.2.1⟩
      · rfl
  simp_rw [hsumK]
  have hfactor : ∑ ω : Quad n,
      (if (ω.1 i, FinDist.prefMask i.val ω.1) = (b1, u1) ∧
          (ω.2.1 i, FinDist.prefMask i.val ω.2.1) = (b2, u2) then
        (resampDist μ).p ω * labelKer G μ i u1 b1 k1 * labelKer G μ i u2 b2 k2
      else 0) =
      (∑ ω : Quad n, if (ω.1 i, FinDist.prefMask i.val ω.1) = (b1, u1) ∧
          (ω.2.1 i, FinDist.prefMask i.val ω.2.1) = (b2, u2) then (resampDist μ).p ω else 0) *
      (labelKer G μ i u1 b1 k1 * labelKer G μ i u2 b2 k2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
  rw [hfactor]
  have hret1 : (∑ ω : Quad n, if (ω.1 i, FinDist.prefMask i.val ω.1) = (b1, u1) ∧
      (ω.2.1 i, FinDist.prefMask i.val ω.2.1) = (b2, u2) then (resampDist μ).p ω else 0) =
      (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b1, u1) *
      (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b2, u2) := by
    have hm := congrArg (fun ν : FinDist (Word n × Word n) =>
        (ν.map (fun p => ((p.1 i, FinDist.prefMask i.val p.1),
                          (p.2 i, FinDist.prefMask i.val p.2)))).p ((b1, u1), (b2, u2)))
      (resampDist_map_ret1 μ)
    rw [FinDist.map_comp] at hm
    have hL : ((resampDist μ).map ((fun p : Word n × Word n =>
        ((p.1 i, FinDist.prefMask i.val p.1), (p.2 i, FinDist.prefMask i.val p.2))) ∘
        fun ω => (ω.1, ω.2.1))).p ((b1, u1), (b2, u2)) =
        ∑ ω : Quad n, if (ω.1 i, FinDist.prefMask i.val ω.1) = (b1, u1) ∧
          (ω.2.1 i, FinDist.prefMask i.val ω.2.1) = (b2, u2) then (resampDist μ).p ω else 0 := by
      simp only [FinDist.map, Function.comp_apply, Prod.mk.injEq]
    have hR : ((μ.prod μ).map (fun p => ((p.1 i, FinDist.prefMask i.val p.1),
        (p.2 i, FinDist.prefMask i.val p.2)))).p ((b1, u1), (b2, u2)) =
        (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b1, u1) *
        (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b2, u2) := by
      simp only [FinDist.map, FinDist.prod, Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hx : (x i, FinDist.prefMask i.val x) = (b1, u1) <;>
      by_cases hy : (y i, FinDist.prefMask i.val y) = (b2, u2) <;>
        simp [hx, hy]
    linarith
  rw [hret1]; ring

lemma liftedDist_map_ret2 :
    (liftedDist G μ i).map (fun x =>
      ((x.1.2.2.1 i, (FinDist.prefMask i.val x.1.2.2.1, x.2.2.2.1)),
       (x.1.2.2.2 i, (FinDist.prefMask i.val x.1.2.2.2, x.2.2.2.2)))) =
    (armLabelDist G μ i).prod (armLabelDist G μ i) := by
  classical
  let e : (Quad n × (Fin K × Fin K × Fin K × Fin K)) ≃
          (Quad n × (Fin K × Fin K × Fin K × Fin K)) :=
    { toFun := fun x => ((x.1.2.2.1, x.1.2.2.2, x.1.1, x.1.2.1),
                         (x.2.2.2.1, x.2.2.2.2, x.2.1, x.2.2.1))
      invFun := fun x => ((x.1.2.2.1, x.1.2.2.2, x.1.1, x.1.2.1),
                          (x.2.2.2.1, x.2.2.2.2, x.2.1, x.2.2.1))
      left_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ => rfl }
  have hinv : (liftedDist G μ i).map e = liftedDist G μ i := by
    ext x
    simp only [FinDist.map]
    refine (Equiv.sum_comp e.symm _).symm.trans ?_
    refine (Finset.sum_congr rfl fun y _ => by
      simp only [e.apply_symm_apply]; rfl).trans ?_
    refine (Finset.sum_eq_single x (fun y _ hne => by split_ifs with h; exact absurd h hne; rfl)
        (fun h => absurd (Finset.mem_univ x) h)).trans ?_
    simp only [↓reduceIte, liftedDist, e, Equiv.coe_fn_symm_mk]
    rw [resampDist_swap_returns_p μ x.1]; ring
  calc (liftedDist G μ i).map (fun x =>
        ((x.1.2.2.1 i, (FinDist.prefMask i.val x.1.2.2.1, x.2.2.2.1)),
         (x.1.2.2.2 i, (FinDist.prefMask i.val x.1.2.2.2, x.2.2.2.2))))
      = ((liftedDist G μ i).map e).map (fun x =>
          ((x.1.1 i, (FinDist.prefMask i.val x.1.1, x.2.1)),
           (x.1.2.1 i, (FinDist.prefMask i.val x.1.2.1, x.2.2.1)))) := by
          rw [FinDist.map_comp]; rfl
    _ = (armLabelDist G μ i).prod (armLabelDist G μ i) := by
          rw [hinv]; exact liftedDist_map_ret1 G μ i

end FranklUnionClosedEntropy
