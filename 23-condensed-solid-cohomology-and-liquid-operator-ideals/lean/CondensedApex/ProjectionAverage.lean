import CondensedDeep.IdentityEnvelope

/-! A uniform finite sampling bound. A sum over all tables factors into one
single-sample moment per row. -/

noncomputable section
namespace CondensedApex.Projection
open Finset Real

variable {I H : Type} [Fintype I] [Fintype H] {K : ℕ}

lemma moment (hK : 0 < K) (f : H → ℝ) (hb : ∀ x, |f x| ≤ 1) (hz : ∑ x, f x = 0) :
    (∑ x, Real.exp (f x / K)) ≤ Fintype.card H * Real.exp (1/(K:ℝ)^2) := by
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hk' : (0:ℝ) < K := by positivity
  have hp (x : H) : Real.exp (f x / K) ≤ Real.exp (1/(K:ℝ)^2) + f x / K := by
    have he : |f x / K| ≤ 1/(K:ℝ) := by
      rw [abs_div,abs_of_pos hk']
      gcongr
      exact hb x
    have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
      (he.trans (one_div_le_one_div_of_le zero_lt_one hk |>.trans_eq one_div_one)))).2
    have hu := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs,div_pow (1:ℝ),one_pow] at hu
    linarith only [hu,h,Real.add_one_le_exp (1/(K:ℝ)^2)]
  refine (sum_le_sum (fun x _ => hp x)).trans_eq ?_
  rw [sum_add_distrib,← sum_div,hz,zero_div,add_zero,sum_const,card_univ,nsmul_eq_mul]

lemma table_moment (hK : 0 < K) (f : H → ℝ) (hb : ∀ x, |f x| ≤ 1) (hz : ∑ x, f x = 0) :
    (∑ u : Fin (K^2) → H, Real.exp ((∑ i, f (u i))/K)) ≤
      Fintype.card (Fin (K^2) → H) * Real.exp 1 := by
  have hk : (0:ℝ) < K := by positivity
  simp_rw [sum_div,Real.exp_sum]
  rw [← Fintype.sum_pow (fun x => Real.exp (f x / K)) (K^2)]
  refine (pow_le_pow_left₀ (by positivity) (moment hK f hb hz) (K^2)).trans_eq ?_
  rw [mul_pow,← Real.exp_nat_mul,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
    Nat.cast_pow,mul_one_div_cancel (by positivity)]

theorem sample [Nonempty H] (hK : 0 < K) (f : I → H → ℝ)
    (hb : ∀ i x, |f i x| ≤ 1) (hz : ∀ i, ∑ x, f i x = 0)
    {D : ℝ} (hd : 2 * Fintype.card I * Real.exp 1 ≤ Real.exp D) :
    ∃ u : Fin (K^2) → H, ∀ i, |∑ j, f i (u j)| ≤ D*K := by
  let T := Fin (K^2) → H
  let z (i : I) (u : T) := (∑ j, f i (u j)) / K
  let weight (i : I) (u : T) := Real.exp (z i u) + Real.exp (-z i u)
  have hw (i : I) : ∑ u, weight i u ≤ 2 * (Fintype.card T:ℝ) * Real.exp 1 := by
    have h := table_moment hK (fun x => -f i x) (by simpa using hb i)
      (by simp [hz i])
    simp only [sum_neg_distrib,neg_div] at h
    unfold weight z
    rw [sum_add_distrib]
    linarith only [h,table_moment hK (f i) (hb i) (hz i)]
  obtain ⟨u,_,hu⟩ := exists_min_image (univ : Finset T)
    (fun u => ∑ i, weight i u) univ_nonempty
  have hu' : ∑ i, weight i u ≤ Real.exp D := by
    apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card T:ℝ) by positivity)
    calc
      _ = ∑ _v : T, ∑ i, weight i u := by rw [sum_const,card_univ,nsmul_eq_mul]
      _ ≤ ∑ v : T, ∑ i, weight i v := sum_le_sum hu
      _ ≤ ∑ _i : I, 2 * (Fintype.card T:ℝ) * Real.exp 1 := by
        rw [sum_comm]
        exact sum_le_sum fun i _ => hw i
      _ ≤ _ := by
        rw [sum_const,card_univ,nsmul_eq_mul]
        apply le_trans _ (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))
        exact le_of_eq (by ring)
  refine ⟨u,fun i => ?_⟩
  have w : weight i u ≤ Real.exp D :=
    (single_le_sum (f := fun i => weight i u)
      (fun _ _ => by unfold weight; positivity) (mem_univ i)).trans hu'
  have he : |z i u| ≤ D := by
    apply Real.exp_le_exp.mp
    apply le_trans _ w
    unfold weight
    rcases le_total 0 (z i u) with h|h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    rw [abs_of_nonpos h]
    exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hp : (0:ℝ) < K := by positivity
  unfold z at he
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp] at he
  exact he

lemma number_bound {q : ℝ} (hq : 1 ≤ q) (v : ℕ) :
    2 * q^v * Real.exp 1 ≤ Real.exp ((v:ℝ)*q+2) := by
  have hv := pow_le_pow_left₀ (show 0 ≤ q by linarith)
    (show q ≤ Real.exp q by linarith only [Real.add_one_le_exp q]) v
  have ht : 2 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  rw [show (v:ℝ)*q+2 = (1+v*q)+1 by ring,Real.exp_add,Real.exp_add,Real.exp_nat_mul]
  gcongr

end CondensedApex.Projection
