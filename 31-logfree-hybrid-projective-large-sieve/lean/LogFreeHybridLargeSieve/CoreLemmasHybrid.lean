import LogFreeHybridLargeSieve.CoreLemmasGram
import LogFreeHybridLargeSieve.CoreLemmasPairs
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace LogFreeHybridLargeSieve

variable {q K : ℕ} [NeZero q] [NeZero K]

theorem primeCount (H : Conductors) (hp : q.Prime) :
    letI := Classical.propDecidable
    (∑ χ : DirichletCharacter ℂ q, if χ.IsPrimitive then (1:ℝ) else 0) = (q:ℝ)-2 := by
  classical
  have e := gramEntry H q 1 1 hp.pos (by simp)
  have h := hp.ne_one
  have hq := NeZero.ne q
  simp [primitive, hq, entry, hp.divisors, Ne.symm h, Nat.totient_prime hp,
    ArithmeticFunction.moebius_apply_prime hp, Nat.div_self hp.pos,
    Nat.cast_sub hp.one_le] at e
  simp
  linarith

omit [NeZero q] in
theorem unitCancel (χ : DirichletCharacter ℂ q) (a : ℕ) (ha : Nat.Coprime a q) :
    χ a * star (χ a) = 1 := by
  rw [MulChar.star_apply', ← MulChar.mul_apply, mul_inv_cancel]
  exact MulChar.one_apply_coe (ZMod.unitOfCoprime a ha)

omit [NeZero q] in
theorem ratioEval (χ : DirichletCharacter ℂ q) (m n N v : ℕ)
    (hn : Nat.Coprime n q) (he : N*n = q*v+m) :
    χ m * star (χ n) = χ N := by
  have h : (N : ZMod q)*n = m := by
    rw [← Nat.cast_mul, he]
    simp
  rw [← h, map_mul, mul_assoc, unitCancel χ n hn, mul_one]

def sample {n : ℕ} (m a : Fin n → ℕ) (y : Fin n → ℝ) (t : ℝ)
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ K) :=
  ∑ i, χ (m i) * ψ (m i) * star (χ (a i)*ψ (a i)) *
    Complex.exp (↑(t*y i)*Complex.I)

def primeSlice (q K : ℕ) [NeZero q] [NeZero K] {n : ℕ}
    (m a : Fin n → ℕ) (y : Fin n → ℝ) (t : ℝ) :=
  letI := Classical.propDecidable
  ∑ χ : DirichletCharacter ℂ q, if χ.IsPrimitive then
    ∑ ψ : DirichletCharacter ℂ K, ‖sample m a y t χ ψ‖^2 else 0

theorem collapse (H : Conductors) (hp : q.Prime) {n : ℕ}
    (m a v : Fin n → ℕ) (N : ℕ) (y : Fin n → ℝ) (t : ℝ)
    (hN : Nat.Coprime N (q*K)) (ha : ∀ i, Nat.Coprime (a i) (q*K))
    (he : ∀ i, N*a i = q*K*v i + m i) :
    primeSlice q K m a y t = ((q:ℝ)-2)*K.totient*
      ‖∑ i, Complex.exp (↑(t*y i)*Complex.I)‖^2 := by
  classical
  have hn {d : ℕ} [NeZero d] (hd : d ∣ q*K) (χ : DirichletCharacter ℂ d) :
      ‖χ N‖ = 1 := by
    have h := congrArg norm (unitCancel χ N (hN.of_dvd_right hd))
    simp at h
    nlinarith [norm_nonneg (χ (N : ZMod d))]
  have hs (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ K) :
      sample m a y t χ ψ = χ N * ψ N * ∑ i, Complex.exp (↑(t*y i)*Complex.I) := by
    unfold sample
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := ratioEval χ (m i) (a i) N (K*v i)
      ((ha i).of_dvd_right (dvd_mul_right _ _)) (by rw [he, mul_assoc])
    have h2 := ratioEval ψ (m i) (a i) N (q*v i)
      ((ha i).of_dvd_right (dvd_mul_left _ _)) (by rw [he, mul_comm q K, mul_assoc])
    rw [star_mul, ← h1, ← h2]
    ring
  have hc := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ K
  rw [Nat.card_eq_fintype_card] at hc
  unfold primeSlice
  rw [← primeCount H hp, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun χ _ => ?_
  split
  · simp only [hs, norm_mul, hn (dvd_mul_right q K) χ, hn (dvd_mul_left K q),
      one_mul, Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul]
  · simp
def rayleigh (q K j : ℕ) [NeZero q] [NeZero K] :=
  let n := 2^j
  let N := U q (2*n-1)
  let m := fun i : Fin n => U q (2*(n-1-i.val)+1)
  let a := fun i : Fin n => U q (2*i.val+1)
  (∫ t in Set.Icc (1/(2*(q:ℝ)^2)) (1/(q:ℝ)^2),
    primeSlice q K m a (logs q n) t) /
      ((n:ℝ)*K.totient*((q:ℝ)^2*(1/(q:ℝ)^2)+(N:ℝ)/K))

theorem rayleighEq (H : Conductors) (hp : q.Prime) (hq : 5 ≤ q) (j : ℕ)
    (he : U q (2*2^j) = q*K) :
    rayleigh q K j = testRatio q (2^j) ((U q (2*2^j-1):ℝ)/K) (logs q (2^j)) := by
  let n := 2^j
  let N := U q (2*n-1)
  let m := fun i : Fin n => U q (2*(n-1-i.val)+1)
  let a := fun i : Fin n => U q (2*i.val+1)
  have hN : Nat.Coprime N (q*K) := by
    rw [← he]
    have h := consecutive q (2*n-1)
    rw [Nat.sub_add_cancel (by exact Nat.one_le_iff_ne_zero.mpr (by unfold n; positivity) : 1 ≤ 2*n)] at h
    exact h
  have ha (i : Fin n) : Nat.Coprime (a i) (q*K) := by
    rw [← he]
    exact Nat.Coprime.of_dvd_left (dvd_mul_left (a i) (m i)) (pairs q j i hq i.isLt).2.1
  have hv (i : Fin n) : N*a i = q*K*U q (2*i.val)+m i := by
    rw [← he]
    exact (pairs q j i hq i.isLt).2.2.2.2
  have hc (t : ℝ) := collapse H hp m a (fun i => U q (2*i.val)) N (logs q n) t hN ha hv
  unfold rayleigh testRatio
  dsimp only
  rw [funext hc]
  rw [MeasureTheory.integral_const_mul]
  have ht := Nat.totient_pos.mpr (NeZero.pos K)
  unfold n
  field_simp
  simp only [mul_comm Complex.I]

end LogFreeHybridLargeSieve
