import GfeReciprocity.HigherReciprocity
import Mathlib.Data.Nat.Factorial.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
An elementary substitute for simultaneous splitting in a compositum.
Grow the last coefficient by a squarefree product of large primes.
At each new prime the required power congruence holds. The product
can be constrained to 1 modulo an arbitrary preassigned modulus.
-/
namespace GfeReciprocity.Descent

variable {a b c n M : ℕ}

theorem largePrimeWithRoot (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ ∃ x : ℕ, a * x^n ≡ b [MOD p] := by
  let t := (B+3).factorial
  let U := a * b^(n-1) * t^n
  have ht : 3 < t := lt_of_le_of_lt (Nat.le_add_left 3 B)
    (Nat.lt_factorial_self (by omega))
  have h₁ : t ≤ t^n := Nat.le_self_pow (by omega) t
  have h₂ : t^n ≤ U := Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (by omega : U-1 ≠ 1)
  have hx : U ≡ 1 [MOD p] :=
    ((Nat.modEq_iff_dvd' (by omega : 1 ≤ U)).mpr hd).symm
  refine ⟨p, ?_, hp, b*t, ?_⟩
  · by_contra! H
    have hpt : p ∣ t := Nat.dvd_factorial hp.pos (by omega)
    have hpu : p ∣ U := dvd_mul_of_dvd_right (dvd_pow hpt hn.ne') _
    exact hp.not_dvd_one ((hx.dvd_iff dvd_rfl).mp hpu)
  · have e : a * (b*t)^n = U*b := by
      dsimp only [U]
      rw [mul_pow, mul_right_comm (a * b^(n-1)), mul_assoc a (b^(n-1)), ← pow_succ,
        Nat.sub_add_cancel hn]
      ring
    rw [e]
    simpa using hx.mul_right b

theorem recurringClass (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) (hm : 0 < M) :
    ∃ r : ℕ, r.Coprime M ∧ ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧
      p ≡ r [MOD M] ∧ ∃ x : ℕ, a * x^n ≡ b [MOD p] := by
  have H : ∃ r : Fin M, ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧
      p ≡ r.val [MOD M] ∧ ∃ x : ℕ, a * x^n ≡ b [MOD p] := by
    by_contra! h
    choose f hf using h
    obtain ⟨p, hgt, hp, x, hx⟩ := largePrimeWithRoot ha hb hn (Finset.univ.sup f)
    let r : Fin M := ⟨p%M, Nat.mod_lt p hm⟩
    have hr : p ≡ r.val [MOD M] := (Nat.mod_modEq p M).symm
    exact hf r p (lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ r)) hgt) hp hr x hx
  obtain ⟨r, hr⟩ := H
  obtain ⟨p, hgt, hp, he, _⟩ := hr M
  have hpc := (Nat.coprime_of_lt_prime hm.ne' hgt hp).symm
  refine ⟨r.val, ?_, hr⟩
  apply Nat.coprime_of_dvd'
  intro q _ hd hm'
  exact Nat.dvd_one.mpr (Nat.eq_one_of_dvd_coprimes hpc hm' ((he.dvd_iff hm').mpr hd))

theorem productClass {r : ℕ} (hr : ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧
    p ≡ r [MOD M] ∧ ∃ x : ℕ, a * x^n ≡ b [MOD p]) (B j : ℕ) :
    ∃ t : ℕ, Squarefree t ∧ (0 < j → B < t) ∧ t ≡ r^j [MOD M] ∧
      ∀ p : ℕ, p.Prime → p ∣ t → B < p ∧ ∃ x : ℕ, a * x^n ≡ b [MOD p] := by
  induction j with
  | zero =>
    refine ⟨1, squarefree_one, by omega, by rw [pow_zero], ?_⟩
    intro p hp hd
    exact (hp.not_dvd_one hd).elim
  | succ i ih =>
    obtain ⟨d, hd, _, hres, hroots⟩ := ih
    obtain ⟨p, hgt, hp, he, hx⟩ := hr (max B d)
    have hdp := (Nat.coprime_of_lt_prime hd.ne_zero ((le_max_right B d).trans_lt hgt) hp).symm
    have hbp := (le_max_left B d).trans_lt hgt
    refine ⟨d*p, (Nat.squarefree_mul hdp).mpr ⟨hd, hp.prime.squarefree⟩, ?_, ?_, ?_⟩
    · exact fun _ => hbp.trans_le (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hd.ne_zero))
    · rw [pow_succ]
      exact hres.mul he
    · intro q hq hqd
      rcases hq.dvd_mul.mp hqd with h | h
      · exact hroots q hq h
      · rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp h]
        exact ⟨hbp, hx⟩

theorem splittingProduct (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) (hm : 0 < M) (B : ℕ) :
    ∃ t : ℕ, Squarefree t ∧ B < t ∧ t ≡ 1 [MOD M] ∧
      ∀ p : ℕ, p.Prime → p ∣ t → B < p ∧ ∃ x : ℕ, a * x^n ≡ b [MOD p] := by
  obtain ⟨r, hc, hr⟩ := recurringClass ha hb hn hm
  obtain ⟨t, ht, hgt, he, hx⟩ := productClass hr B M.totient
  exact ⟨t, ht, hgt (Nat.totient_pos.mpr hm), he.trans (Nat.ModEq.pow_totient hc), hx⟩

/-- The modulus M can encode all the old local tests, including
an arbitrary two-adic precision. The root conditions at new primes
are supplied separately, without an appeal to prime distribution. -/
theorem unboundedCertificates (cert : Certificate a b c n)
    (hn : 0 < n) (hm : 0 < M) (B : ℕ) :
    ∃ t : ℕ, B < t ∧ t ≡ 1 [MOD M] ∧ Certificate a b (c*t) n ∧
      ∀ p : ℕ, p.Prime → p ∣ t → B < p ∧ ∃ x : ℕ, a * x^(2*n) ≡ b [MOD p] := by
  have hab := cert.abSquarefree.ne_zero
  have hc := cert.cSquarefree.ne_zero
  have ha := Nat.pos_of_ne_zero (left_ne_zero_of_mul hab)
  have hb := Nat.pos_of_ne_zero (right_ne_zero_of_mul hab)
  have hc' := Nat.pos_of_ne_zero hc
  obtain ⟨t, ht, hgt, he, hx⟩ := splittingProduct ha hb
    (by omega : 0 < 2*n) (by positivity : 0 < (a*b*c)*M) B
  have he' := he.of_mul_right M
  have he'' : t.Coprime (a*b*c) := Nat.coprime_of_mul_modEq_one 1 (by simpa using he')
  obtain ⟨htab, htc⟩ := Nat.coprime_mul_iff_left.mp he''.symm
  exact ⟨t, hgt, he.of_mul_left (a*b*c),
    extendCertificate cert ht htab htc (he'.of_mul_right c), hx⟩

#print axioms largePrimeWithRoot
#print axioms recurringClass
#print axioms productClass
#print axioms splittingProduct
#print axioms unboundedCertificates

end GfeReciprocity.Descent
