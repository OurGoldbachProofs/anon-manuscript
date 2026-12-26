import CondensedZenith.FakeProjection

/-! Entrywise perturbations of an average over an antichain of restrictions. -/

noncomputable section
open Matrix Finset
namespace CondensedZenith.Fake

variable {ι S : Type} [Fintype ι]

lemma on_sector {A P : Matrix ι ι ℝ} {m : ℝ} (ht : Pᵀ = P) (hi : P * P = P)
    (h : P*A = m • P) :
    energy (P*A) = m^2 * P.trace ∧ (P*A).trace = m * P.trace := by
  rw [h,energy,transpose_smul,ht,smul_mul_assoc,mul_smul_comm,hi,smul_smul,trace_smul,
    trace_smul,smul_eq_mul,smul_eq_mul,pow_two]
  exact ⟨rfl,rfl⟩

theorem spectral_rank (P A T : Matrix ι ι ℝ) {N M L Z r e m : ℝ}
    (hN : (Fintype.card ι : ℝ) = N)
    (hp : 0 < N*M) (hr : 0 ≤ r) (he : 0 ≤ e)
    (ht : Pᵀ = P) (hi : P*P = P) (h : P*A = m • P)
    (hl : Z/2 ≤ P.trace) (hu : P.trace ≤ Z) (hm : |m| * Z = N*M)
    (hsum : (∑ i, ∑ j, |P i j|) ≤ 4*(N*M)*L)
    (hsmall : e*L ≤ 1/16) (hz : r ≤ Z) (hsq : r*e^2 ≤ M^2)
    (happrox : ∀ i j, |T i j-A i j| ≤ e) :
    r ≤ 64*T.rank := by
  obtain ⟨hen,htr⟩ := on_sector ht hi h
  apply witness_rank P A T N M L r e hN hp hr he ht hi _ hsum _ hsmall hsq happrox
  · rw [htr,abs_mul,abs_of_nonneg (by linarith only [hr,hz,hl] : 0 ≤ P.trace),← hm]
    linarith only [mul_le_mul_of_nonneg_left hl (abs_nonneg m)]
  rw [hen,← hm,mul_pow,sq_abs]
  have hZ := hr.trans hz
  have hs := mul_le_mul_of_nonneg_left hu (mul_nonneg hr (sq_nonneg m))
  linarith only [hs,mul_le_mul_of_nonneg_right hz (mul_nonneg (sq_nonneg m) hZ)]

variable [Fintype S] [SemilatticeInf S] [DecidableLE S] [DecidableEq S]

theorem antichain_rank {Q : S → Matrix ι ι ℝ} (T : Matrix ι ι ℝ)
    {a : S → S → ℝ} {b : S → ℝ} {U : Finset S}
    {N M L Z r e c scale : ℝ}
    (hQ : ∀ s t, Q s * Q t = Q (s ⊓ t)) (ht : ∀ s, (Q s)ᵀ = Q s)
    (ha : sumBelow a) (hb : sumAbove a)
    (hu : ∀ u ∈ U, ∀ v ∈ U, u ≤ v → u = v) (hc : ∀ u ∈ U, b u = c)
    (hN : (Fintype.card ι : ℝ) = N) (hp : 0 < N*M)
    (htr : Z/2 ≤ (spectral Q a U).trace) (htr' : (spectral Q a U).trace ≤ Z)
    (hm : |scale*c| * Z = N*M)
    (hsum : (∑ i, ∑ j, |spectral Q a U i j|) ≤ 4*(N*M)*L)
    (hr : 0 ≤ r) (he : 0 ≤ e) (hsmall : e*L ≤ 1/16)
    (hz : r ≤ Z) (hsq : r*e^2 ≤ M^2)
    (happrox : ∀ i j, |T i j-(scale • ∑ v ∈ U, part Q b v) i j| ≤ e) :
    r ≤ 64*T.rank := by
  refine spectral_rank (spectral Q a U) _ T hN hp hr he (symmetric ht a U)
    (idempotent hQ ha hb U) ?_ htr htr' hm hsum hsmall hz hsq happrox
  rw [mul_smul_comm,eigen hQ ha hb hu hc,smul_smul]

end CondensedZenith.Fake
