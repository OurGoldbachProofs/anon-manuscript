import CondensedAnalytic.OperatorIdeals.C3Assemble
import CondensedAnalytic.OperatorIdeals.C3Threshold

/-! Half-nuclear size of the identity on real finite-dimensional ℓ¹.
The infimum ranges over countable norm-convergent operator series. -/
noncomputable section
open Finset
namespace CondensedAnalytic.OperatorIdeals.C3

abbrev One (n : ℕ) := PiLp 1 (fun _ : Fin n => ℝ)

def bills (n : ℕ) : Set ℝ :=
  {a | ∃ (φ : ℕ → One n →L[ℝ] ℝ) (y : ℕ → One n),
    HasSum (fun k => (φ k).smulRight (y k)) (ContinuousLinearMap.id ℝ (One n)) ∧
      Summable (fun k => Real.sqrt (‖φ k‖ * ‖y k‖)) ∧
      (∑' k, Real.sqrt (‖φ k‖ * ‖y k‖))^2 = a}

def N (n : ℕ) := sInf (bills n)

def orders : Set ℝ := (fun n : ℕ => Real.logb n (N n)) '' {n | 2 ≤ n}

def exponent := sInf orders

variable {n : ℕ}

lemma bills_bdd (n : ℕ) : BddBelow (bills n) := by
  refine ⟨0,?_⟩
  rintro b ⟨_,_,_,_,rfl⟩
  exact sq_nonneg _

def pairing (x : Fin n → ℝ) : One n →L[ℝ] ℝ :=
  ∑ j, x j • PiLp.proj (𝕜 := ℝ) 1 (fun _ : Fin n => ℝ) j

lemma pairing_eval (x : Fin n → ℝ) (u : One n) :
    pairing x u = ∑ j, x j * u j := by
  rw [pairing,_root_.sum_apply]
  rfl

lemma pairing_norm (x : Fin n → ℝ) : ‖pairing x‖ ≤ ‖x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro u
  rw [pairing_eval,PiLp.norm_eq_of_L1,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_le_pi_norm _ i) (norm_nonneg _)

theorem rank_one_identity {τ : Type} [Fintype τ] (x y : τ → Fin n → ℝ)
    (h : ∀ i j, eye i j = ∑ t, y t i * x t j) :
    (∑ t, (pairing (x t)).smulRight (WithLp.toLp 1 (y t))) =
      ContinuousLinearMap.id ℝ (One n) := by
  apply ContinuousLinearMap.ext
  intro u
  apply PiLp.ext
  intro i
  let P := PiLp.proj (𝕜 := ℝ) 1 (fun _ : Fin n => ℝ) i
  change P ((_ : One n →L[ℝ] One n) u) = u i
  rw [_root_.sum_apply,map_sum]
  simp only [P,PiLp.proj_apply,ContinuousLinearMap.smulRight_apply,PiLp.smul_apply,
    smul_eq_mul,pairing_eval,sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ j, eye i j * u j := by
      refine sum_congr rfl fun j _ => ?_
      rw [h,sum_mul]
      exact sum_congr rfl fun t _ => by change x t j * u j * y t i = _; ring
    _ = _ := by simp [eye]

theorem finite_bill {τ : Type} [Fintype τ] (φ : τ → One n →L[ℝ] ℝ) (y : τ → One n)
    (h : (∑ t, (φ t).smulRight (y t)) = ContinuousLinearMap.id ℝ (One n)) :
    (∑ t, Real.sqrt (‖φ t‖ * ‖y t‖))^2 ∈ bills n := by
  let g (t : τ) := (Fintype.equivFin τ t).val
  have hg : Function.Injective g :=
    Fin.val_injective.comp (Fintype.equivFin τ).injective
  let F := Function.extend g φ (fun _ => 0)
  let v := Function.extend g y (fun _ => 0)
  have h₁ : HasSum (fun k => (F k).smulRight (v k)) (ContinuousLinearMap.id ℝ (One n)) := by
    apply (hg.hasSum_iff ?_).mp
    · rw [← h]
      apply (hasSum_fintype _).congr_fun
      intro t
      simp only [Function.comp_apply,F,v,hg.extend_apply]
    intro k hk
    ext u
    simp [F,v,Function.extend_apply' _ _ _ hk]
  have h₂ : HasSum (fun k => Real.sqrt (‖F k‖ * ‖v k‖))
      (∑ t, Real.sqrt (‖φ t‖ * ‖y t‖)) := by
    apply (hg.hasSum_iff ?_).mp
    · apply (hasSum_fintype _).congr_fun
      intro t
      simp only [Function.comp_apply,F,v,hg.extend_apply]
    intro k hk
    simp [F,v,Function.extend_apply' _ _ _ hk]
  exact ⟨F,v,h₁,h₂.summable,congrArg (fun z => z^2) h₂.tsum_eq⟩

theorem bill_of_cost {b : ℝ} (hc : HalfCost (eye (ι := Fin n)) b) :
    ∃ a ∈ bills n, a ≤ b := by
  obtain ⟨τ,ft,x,y,h,hb⟩ := hc
  refine ⟨_,finite_bill _ _ (rank_one_identity x y h),?_⟩
  refine (pow_le_pow_left₀ (sum_nonneg fun _ _ => Real.sqrt_nonneg _)
    (sum_le_sum fun t _ => ?_) 2).trans hb
  apply Real.sqrt_le_sqrt
  rw [PiLp.norm_eq_of_L1]
  simp only [Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pairing_norm _) (sum_nonneg fun _ _ => abs_nonneg _)

lemma bills_nonempty (n : ℕ) : (bills n).Nonempty := by
  obtain ⟨a,h,_⟩ := bill_of_cost (n := n) (direct_cost eye zero_le_one fun i h => by
    unfold eye; split <;> norm_num)
  exact ⟨a,h⟩

theorem N_upper {ι : Type} [Fintype ι] [DecidableEq ι] (hn : Fintype.card ι = n)
    {b : ℝ} (hc : HalfCost (eye (ι := ι)) b) : N n ≤ b := by
  let e := (Fintype.equivFinOfCardEq hn).symm
  have hc' : HalfCost (eye (ι := Fin n)) b := by
    obtain ⟨τ,ft,x,y,h,hb⟩ := hc
    refine ⟨τ,ft,fun t i => x t (e i),fun t i => y t (e i),?_,?_⟩
    · intro i j
      simpa only [eye,e.injective.eq_iff] using h (e i) (e j)
    refine (pow_le_pow_left₀ (sum_nonneg fun _ _ => Real.sqrt_nonneg _)
      (sum_le_sum fun t _ => ?_) 2).trans hb
    apply Real.sqrt_le_sqrt
    rw [Equiv.sum_comp e (fun i => |y t i|)]
    exact mul_le_mul_of_nonneg_right
      ((pi_norm_le_iff_of_nonneg (norm_nonneg (x t))).mpr fun i => norm_le_pi_norm _ _)
      (sum_nonneg fun _ _ => abs_nonneg _)
  obtain ⟨a,ha,hab⟩ := bill_of_cost hc'
  exact (csInf_le (bills_bdd n) ha).trans hab

theorem N_lower (n : ℕ) : 2 * (n:ℝ)^2 / (1 + Real.sqrt n) ≤ N n := by
  apply le_csInf (bills_nonempty n)
  rintro _ ⟨φ,y,hs,hm,rfl⟩
  let e (j : Fin n) : One n := PiLp.single 1 j 1
  let x (t : ℕ) (j : Fin n) := φ t (e j)
  let v (t : ℕ) := (y t).ofLp
  have he (i j : Fin n) : HasSum (fun k => v k i * x k j) (if i=j then 1 else 0) := by
    have h := (hs.mapL (ContinuousLinearMap.apply ℝ (One n) (e j))).mapL
      (PiLp.proj (𝕜 := ℝ) 1 (fun _ : Fin n => ℝ) i)
    simpa only [PiLp.proj_apply,ContinuousLinearMap.apply_apply,ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply,PiLp.smul_apply,smul_eq_mul,mul_comm,
      v,x,e,PiLp.single_apply] using h
  have hd (k) : Real.sqrt (price x v k) ≤ Real.sqrt (‖φ k‖*‖y k‖) := by
    have hx : ‖x k‖ ≤ ‖φ k‖ := by
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro j
      exact ((φ k).le_opNorm (e j)).trans_eq (by simp [e,PiLp.norm_single])
    apply Real.sqrt_le_sqrt
    rw [price_eq]
    apply (mul_le_mul_of_nonneg_right hx (sum_nonneg fun _ _ => abs_nonneg _)).trans_eq
    simp only [PiLp.norm_eq_of_L1,Real.norm_eq_abs,v]
  have hm' := Summable.of_nonneg_of_le (fun k => Real.sqrt_nonneg _) hd hm
  exact (half_lower he hm').trans
    (pow_le_pow_left₀ (tsum_nonneg fun _ => Real.sqrt_nonneg _) (hm'.tsum_le_tsum hd hm) 2)

end CondensedAnalytic.OperatorIdeals.C3
