import CondensedCrown.FiniteSeries

noncomputable section
open Finset Filter Topology
open CondensedAnalytic.OperatorIdeals CondensedAnalytic.OperatorIdeals.C3
namespace CondensedCrown.Prices

open CondensedDeep
variable {n : ℕ}
theorem recover {a : ℝ} (ha : a ∈ bills n) :
    ∃ b, series (eye (ι := Fin n)) b ∧ b^2 ≤ a := by
  obtain ⟨φ,y,h,hc,rfl⟩ := ha
  let e (j : Fin n) : One n := PiLp.single 1 j 1
  let x (k : ℕ) (j : Fin n) := φ k (e j)
  let z (k : ℕ) := (y k).ofLp
  let d (k : ℕ) := Real.sqrt (‖x k‖ * ∑ i, |z k i|)
  have hd (k : ℕ) : d k ≤ Real.sqrt (‖φ k‖ * ‖y k‖) := by
    have hx : ‖x k‖ ≤ ‖φ k‖ := by
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro j
      exact ((φ k).le_opNorm (e j)).trans_eq (by simp [e,PiLp.norm_single])
    apply Real.sqrt_le_sqrt
    apply (mul_le_mul_of_nonneg_right hx (sum_nonneg fun i _ => abs_nonneg (z k i))).trans_eq
    simp only [PiLp.norm_eq_of_L1,Real.norm_eq_abs,z]
  have hs := Summable.of_nonneg_of_le (fun k => show 0 ≤ d k from Real.sqrt_nonneg _) hd hc
  refine ⟨_,⟨x,z,?_,hs.hasSum⟩,pow_le_pow_left₀
    (tsum_nonneg fun _ => Real.sqrt_nonneg _) (hs.tsum_le_tsum hd hc) 2⟩
  intro i j
  have ht := (h.mapL (ContinuousLinearMap.apply ℝ (One n) (e j))).mapL
    (PiLp.proj (𝕜 := ℝ) 1 (fun _ : Fin n => ℝ) i)
  simpa only [PiLp.proj_apply,ContinuousLinearMap.apply_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply,PiLp.smul_apply,smul_eq_mul,mul_comm,
    z,x,e,PiLp.single_apply,eye] using ht

theorem fixed_order (n : ℕ) :
    C3.N n = sInf {a | HalfCost (eye (ι := Fin n)) a} := by
  have hu := direct_cost (eye (ι := Fin n)) zero_le_one fun i j => by
    unfold eye; split <;> norm_num
  refine le_antisymm (le_csInf ⟨_,hu⟩ fun _ h => N_upper (Fintype.card_fin _) h) ?_
  rw [same_price]
  refine le_csInf (bills_nonempty n) ?_
  intro a ha
  obtain ⟨b,hb,hl⟩ := recover ha
  refine (csInf_le (s := {a | ∃ d, series (eye (ι := Fin n)) d ∧ a = d^2}) ?_ ⟨b,hb,rfl⟩).trans hl
  refine ⟨0,?_⟩
  rintro _ ⟨d,_,rfl⟩
  exact sq_nonneg _

theorem exact_exponent : C3.exponent = Tensor.expn := by
  refine le_antisymm Tensor.lower (le_csInf ⟨_,2,by simp,rfl⟩ ?_)
  rintro _ ⟨m,hm,rfl⟩
  have h : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m from hm)
  have hp : 0 < C3.N m := lt_of_lt_of_le (by positivity) (pointwise_lower hm)
  apply (Real.le_logb_iff_rpow_le h hp).mpr
  rw [fixed_order]
  have hu := direct_cost (eye (ι := Fin m)) zero_le_one fun i j => by
    unfold eye; split <;> norm_num
  refine le_csInf ⟨_,hu⟩ ?_
  intro a ha
  have ha' := hp.trans_le (N_upper (Fintype.card_fin _) ha)
  apply (Real.le_logb_iff_rpow_le h ha').mp
  have he : Real.logb m a ∈ Tensor.Orders :=
    ⟨Fin m,inferInstance,inferInstance,a,by simpa,ha',ha,by rw [Fintype.card_fin]⟩
  exact csInf_le Tensor.bounded he

end CondensedCrown.Prices
