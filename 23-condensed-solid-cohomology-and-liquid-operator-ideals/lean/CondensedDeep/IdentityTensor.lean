import CondensedAnalytic.OperatorIdeals.C4

noncomputable section
open Finset
open CondensedAnalytic.OperatorIdeals CondensedAnalytic.OperatorIdeals.C3

namespace CondensedDeep.Tensor

def Orders : Set ℝ := {b | ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (a : ℝ),
    2 ≤ Fintype.card D ∧ 0 < a ∧ HalfCost (eye (ι := D)) a ∧ b = Real.logb (Fintype.card D) a}

def expn := sInf Orders

lemma inhabited_orders : Orders.Nonempty := by
  have h := direct_cost (eye (ι := Fin 2)) zero_le_one fun i j => by
    unfold eye
    split <;> norm_num
  exact ⟨_,Fin 2,inferInstance,inferInstance,_,by simp,by norm_num,h,rfl⟩

lemma dominates {b : ℝ} (hb : b ∈ Orders) : C3.exponent ≤ b := by
  obtain ⟨D,ft,de,c,hn,_,hc,rfl⟩ := hb
  have h : 1 < (Fintype.card D : ℝ) := by exact_mod_cast (by omega : 1 < Fintype.card D)
  have hp : 0 < C3.N (Fintype.card D) :=
    lt_of_lt_of_le (by positivity) (pointwise_lower hn)
  have hd : BddBelow C3.orders := by
    refine ⟨(3:ℝ)/2,?_⟩
    rintro _ ⟨n,hn',rfl⟩
    exact order_lower hn'
  exact (csInf_le hd ⟨Fintype.card D,hn,rfl⟩).trans
    (Real.logb_le_logb_of_le h hp (N_upper rfl hc))

theorem bounded : BddBelow Orders := ⟨C3.exponent,fun _ => dominates⟩

theorem lower : C3.exponent ≤ expn := le_csInf inhabited_orders fun _ => dominates

lemma product {D E : Type} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]
    {a b : ℝ} (ha : HalfCost (eye (ι := D)) a) (hb : HalfCost (eye (ι := E)) b) :
    HalfCost (eye (ι := D × E)) (a*b) := by
  obtain ⟨τ,ft,x,y,he,hc⟩ := ha
  obtain ⟨υ,fu,z,w,hf,hd⟩ := hb
  let f (t : τ × υ) (i : D × E) := x t.1 i.1 * z t.2 i.2
  let g (t : τ × υ) (i : D × E) := y t.1 i.1 * w t.2 i.2
  refine ⟨τ × υ,inferInstance,f,g,?_,?_⟩
  · rintro ⟨i,j⟩ ⟨k,l⟩
    have h : eye (i,j) (k,l) = eye i k * eye j l := by
      by_cases hi : i = k <;> by_cases hj : j = l <;> simp [eye,hi,hj]
    rw [h,he,hf,Fintype.sum_prod_type,Fintype.sum_mul_sum]
    exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by dsimp [f,g]; ring
  let P (s : τ) := ‖x s‖ * ∑ i, |y s i|
  let Q (t : υ) := ‖z t‖ * ∑ j, |w t j|
  have heq (s : τ) (t : υ) :
      Real.sqrt (‖f (s,t)‖ * ∑ i, |g (s,t) i|) ≤ Real.sqrt (P s) * Real.sqrt (Q t) := by
    rw [← Real.sqrt_mul (show 0 ≤ P s by unfold P; positivity)]
    apply Real.sqrt_le_sqrt
    have hn : ‖f (s,t)‖ ≤ ‖x s‖ * ‖z t‖ := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      rintro ⟨i,j⟩
      change ‖x s i * z t j‖ ≤ ‖x s‖ * ‖z t‖
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm _ _) (norm_le_pi_norm _ _)
        (norm_nonneg _) (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_right hn (sum_nonneg fun _ _ => abs_nonneg _)).trans_eq ?_
    simp only [Fintype.sum_prod_type,g,abs_mul,← Fintype.sum_mul_sum,P,Q]
    ring
  rw [Fintype.sum_prod_type]
  refine (pow_le_pow_left₀ (by positivity) (sum_le_sum fun s _ =>
    sum_le_sum fun t _ => heq s t) 2).trans ?_
  rw [← Fintype.sum_mul_sum,mul_pow]
  exact mul_le_mul hc hd (sq_nonneg _) ((sq_nonneg _).trans hc)

lemma repeat_cost {D : Type} [Fintype D] [DecidableEq D] {b : ℝ}
    (hb : HalfCost (eye (ι := D)) b) (k : ℕ) :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E), Fintype.card E = Fintype.card D ^ (k+1) ∧
      HalfCost (eye (ι := E)) (b^(k+1)) := by
  induction k with
  | zero => exact ⟨D,inferInstance,inferInstance,by simp,by simpa using hb⟩
  | succ k ih =>
    obtain ⟨E,ft,de,he,hc⟩ := ih
    exact ⟨E × D,inferInstance,inferInstance,by rw [Fintype.card_prod,he,pow_succ _ (k+1)],
      by rw [pow_succ _ (k+1)]; exact product hc hb⟩

theorem tensor (a : ℝ) (ha : expn < 2-a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m →
      ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (u : ℝ),
        m ≤ Fintype.card D ∧ 0 ≤ u ∧ HalfCost (eye (ι := D)) u ∧ u ≤ C*(m:ℝ)^(2-a) := by
  have hu : 0 ≤ 2-a := by linarith only [C3.new_range.1,lower,ha]
  obtain ⟨_,⟨D,ft,de,b,hn,hb,hc,rfl⟩,h⟩ := exists_lt_of_csInf_lt inhabited_orders ha
  let n := Fintype.card D
  have hn' : 1 < n := hn
  have hp : 1 < (n:ℝ) := by exact_mod_cast hn'
  have he : b < (n:ℝ)^(2-a) := (Real.logb_lt_iff_lt_rpow hp hb).mp h
  refine ⟨b,hb.le,fun m hm => ?_⟩
  let k := Nat.log n m
  obtain ⟨E,ft',de',hE,hE'⟩ := repeat_cost hc k
  refine ⟨E,ft',de',_,by rw [hE]; exact (Nat.lt_pow_succ_log_self hn' m).le,
    pow_nonneg hb.le _,hE',?_⟩
  rw [pow_succ']
  apply mul_le_mul_of_nonneg_left _ hb.le
  apply (pow_le_pow_left₀ hb.le he.le k).trans
  rw [← Real.rpow_mul_natCast (by positivity),mul_comm,Real.rpow_natCast_mul (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ hu
  exact_mod_cast Nat.pow_log_le_self n (show m ≠ 0 by omega)

end CondensedDeep.Tensor
