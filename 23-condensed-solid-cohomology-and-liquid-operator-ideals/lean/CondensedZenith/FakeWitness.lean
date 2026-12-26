import CondensedZenith.FakeTrace

/-! A witness for the entrywise approximate rank of a real matrix.
The witness is an orthogonal projection with a large trace pairing. -/

noncomputable section
open Matrix Module Finset
namespace CondensedZenith.Fake

variable {ι : Type} [Fintype ι]

lemma energy_add (A B : Matrix ι ι ℝ) :
    energy (A+B) ≤ 2*(energy A+energy B) := by
  rw [energy_eq,energy_eq,energy_eq,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [Matrix.add_apply]
  linarith only [sq_nonneg (A j i-B j i)]

lemma energy_small {A : Matrix ι ι ℝ} {e : ℝ} (he : ∀ i j, |A i j| ≤ e) :
    energy A ≤ (Fintype.card ι : ℝ)^2 * e^2 := by
  rw [energy_eq]
  calc
    _ ≤ ∑ _i : ι, ∑ _j : ι, e^2 := sum_le_sum fun i _ => sum_le_sum fun j _ => by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (he j i) 2
    _ = _ := by rw [sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul]; ring

lemma trace_small {P A : Matrix ι ι ℝ} {e : ℝ} (he : ∀ i j, |A i j| ≤ e) :
    |(P*A).trace| ≤ (∑ i, ∑ j, |P i j|)*e := by
  rw [Matrix.trace,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [diag_apply,Matrix.mul_apply,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (he _ _) (abs_nonneg _)

lemma witness_numeric {a b r t : ℝ} (ha : 0 < a) (hr : 0 ≤ r)
    (ht : 0 ≤ t) (hlo : a/4 ≤ |b|) {d : ℝ}
    (htr : b^2 ≤ t*d) (hhi : r*d ≤ 4*a^2) : r ≤ 64*t := by
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ a/4) hlo 2
  rw [sq_abs] at h
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos ha)
  linarith only [mul_le_mul_of_nonneg_left (h.trans htr) hr,
    mul_le_mul_of_nonneg_left hhi ht]

set_option maxHeartbeats 600000 in
theorem witness_rank (P A T : Matrix ι ι ℝ) (N M L r e : ℝ)
    (hN : (Fintype.card ι : ℝ) = N)
    (hp : 0 < N*M) (hr : 0 ≤ r) (he : 0 ≤ e)
    (ht : Pᵀ = P) (hi : P*P = P)
    (htr : N*M/2 ≤ |(P*A).trace|)
    (hsum : (∑ i, ∑ j, |P i j|) ≤ 4*(N*M)*L)
    (hen : r*energy (P*A) ≤ (N*M)^2)
    (hsmall : e*L ≤ 1/16) (hsq : r*e^2 ≤ M^2)
    (happrox : ∀ i j, |T i j-A i j| ≤ e) :
    r ≤ 64*T.rank := by
  have h : ∀ i j, |(T-A) i j| ≤ e := happrox
  have h₀ := trace_small (P := P) h
  rw [Matrix.mul_sub,trace_sub,abs_sub_comm] at h₀
  have hlo : N*M/4 ≤ |(P*T).trace| := by
    have h₁ := (h₀.trans (mul_le_mul_of_nonneg_right hsum he))
    linarith only [htr,h₁,abs_sub_abs_le_abs_sub (P*A).trace (P*T).trace,
      mul_le_mul_of_nonneg_left hsmall hp.le]
  have hhi : r*energy (P*T) ≤ 4*(N*M)^2 := by
    have h₁ := (contract P (T-A) ht hi).trans (energy_small h)
    rw [hN,Matrix.mul_sub] at h₁
    have h₂ := energy_add (P*A) (P*(T-A))
    rw [Matrix.mul_sub,add_sub_cancel] at h₂
    linarith only [hen,mul_le_mul_of_nonneg_left h₂ hr,
      mul_le_mul_of_nonneg_left h₁ hr,mul_le_mul_of_nonneg_left hsq (sq_nonneg N)]
  have hrank : ((P*T).rank:ℝ) ≤ T.rank := by exact_mod_cast Matrix.rank_mul_le_right P T
  exact (witness_numeric hp hr (Nat.cast_nonneg (P*T).rank) hlo
    (trace_rank_bound (P*T)) hhi).trans (mul_le_mul_of_nonneg_left hrank (by norm_num))

end CondensedZenith.Fake
