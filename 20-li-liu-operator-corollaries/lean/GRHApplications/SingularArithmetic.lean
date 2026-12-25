module

/- Adapted from @JasperHuwww, goldbach-grh-circle-toolkit,
   TwistedPrimeSumGRH/TwistedPrimeSumGRH.lean, MajorArcGRH.lean and MajorArcSingular.lean (Apache-2.0).
   Only finite sums and products are used. Ported to GRHPillars.phase and the
   present namespace, with the analytic dependencies removed. -/

public import GRHPillars.ArCentre

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! # Möbius expansion of Ramanujan sums and Euler products -/

namespace GRHApplications.Singular
noncomputable section
open Complex Finset ArithmeticFunction GRHPillars

lemma ex_add (s t : ℝ) : phase (s + t) = phase s * phase t := by
  unfold phase; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma ex_int (k : ℤ) : phase k = 1 := by
  unfold phase
  rw [Complex.exp_eq_one_iff]; exact ⟨k, by push_cast; ring⟩

lemma ex_nat_mul (n : ℕ) (t : ℝ) : phase (n * t) = phase t ^ n := by
  induction n with
  | zero => simp [phase]
  | succ n ih => rw [pow_succ, ← ih, ← ex_add]; congr 1; push_cast; ring

lemma ex_eq_one_iff (t : ℝ) : phase t = 1 ↔ ∃ k : ℤ, t = k := by
  unfold phase
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h2 : ((t : ℂ)) * (2 * Real.pi * Complex.I) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [← hk]; ring
    have := mul_right_cancel₀ hpi h2
    exact_mod_cast this
  · rintro ⟨k, rfl⟩; exact ⟨k, by push_cast; ring⟩

/-- A geometric sum of a nontrivial `m`-th root of unity vanishes. -/
lemma geom_ex_zero (m : ℕ) (t : ℝ) (hm : ∃ k : ℤ, (m : ℝ) * t = k) (hne : ¬ ∃ k : ℤ, t = k) :
    ∑ n ∈ range m, phase (n * t) = 0 := by
  have hz : phase t ≠ 1 := fun h => hne ((ex_eq_one_iff t).mp h)
  have hzm : phase t ^ m = 1 := by
    obtain ⟨k, hk⟩ := hm; rw [← ex_nat_mul, hk, ex_int]
  simp_rw [ex_nat_mul]
  rw [geom_sum_eq hz, hzm, sub_self, zero_div]

/-- The Möbius function detects coprimality: summing `μ d` over the divisors `d` of `q`
that also divide `n` gives `1` if `n` and `q` are coprime and `0` otherwise. -/
theorem aux_sum_moebius_dvd_eq (n q : ℕ) (hq : q ≠ 0) :
    ∑ d ∈ q.divisors, (if d ∣ n then (ArithmeticFunction.moebius d : ℂ) else 0) =
      if n.Coprime q then 1 else 0 := by
  rw [← Finset.sum_filter]
  have h1 : q.divisors.filter (fun d => d ∣ n) = (Nat.gcd n q).divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hdq, _⟩, hdn⟩
      exact ⟨⟨hdn, hdq⟩, Nat.gcd_ne_zero_right hq⟩
    · rintro ⟨⟨hdn, hdq⟩, _⟩
      exact ⟨⟨hdq, hq⟩, hdn⟩
  rw [h1]
  have h2 := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd n q))
    ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h2
  have h3 : ∑ d ∈ (Nat.gcd n q).divisors, (ArithmeticFunction.moebius d : ℂ) =
      ((∑ d ∈ (Nat.gcd n q).divisors, ArithmeticFunction.moebius d : ℤ) : ℂ) := by
    push_cast
    rfl
  rw [h3, h2]
  unfold Nat.Coprime
  split_ifs <;> simp

/-- The multiples of `d` below `q` are the numbers `d * s` with `s < q / d`. -/
theorem aux_sum_filter_dvd_range {q d : ℕ} (hd : 0 < d) (hdq : d ∣ q) (f : ℕ → ℂ) :
    ∑ n ∈ (range q).filter (fun n => d ∣ n), f n = ∑ s ∈ range (q / d), f (d * s) := by
  obtain ⟨m, rfl⟩ := hdq
  rw [Nat.mul_div_cancel_left m hd]
  refine Finset.sum_nbij' (fun n : ℕ => n / d) (fun s : ℕ => d * s) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    simp only [Finset.mem_range]
    obtain ⟨hnq, k, rfl⟩ := hn
    rw [Nat.mul_div_cancel_left k hd]
    exact Nat.lt_of_mul_lt_mul_left hnq
  · intro s hs
    simp only [Finset.mem_range] at hs
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.mul_lt_mul_of_pos_left hs hd, Dvd.intro s rfl⟩
  · intro n hn
    simp only [Finset.mem_filter] at hn
    exact Nat.mul_div_cancel' hn.2
  · intro s _
    exact Nat.mul_div_cancel_left s hd
  · intro n hn
    simp only [Finset.mem_filter] at hn
    rw [Nat.mul_div_cancel' hn.2]

/-- Möbius expansion of a sum over the residues coprime to `q`. -/
theorem aux_sum_coprime_eq_sum_divisors {q : ℕ} (hq : q ≠ 0) (f : ℕ → ℂ) :
    ∑ n ∈ (range q).filter (fun n => n.Coprime q), f n =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) * ∑ s ∈ range (q / d), f (d * s) := by
  rw [Finset.sum_filter]
  have step1 : ∀ n ∈ range q, (if n.Coprime q then f n else 0) =
      ∑ d ∈ q.divisors, (if d ∣ n then (ArithmeticFunction.moebius d : ℂ) * f n else 0) := by
    intro n _
    have h1 : ∑ d ∈ q.divisors, (if d ∣ n then (ArithmeticFunction.moebius d : ℂ) * f n else 0) =
        (∑ d ∈ q.divisors, (if d ∣ n then (ArithmeticFunction.moebius d : ℂ) else 0)) * f n := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      split_ifs <;> simp
    rw [h1, aux_sum_moebius_dvd_eq n q hq]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl step1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  rw [Nat.mem_divisors] at hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd.1 (Nat.pos_of_ne_zero hq)
  rw [← Finset.sum_filter, ← Finset.mul_sum, aux_sum_filter_dvd_range hd0 hd.1 f]

/-- The major-arc coefficient `μ(q)/φ(q)`. -/
noncomputable def mq (q : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)

/-- Ramanujan-type sum `c_q(m) = ∑_{a < q, (a, q) = 1} e(-m a / q)`. -/
noncomputable def cq (q : ℕ) (m : ℤ) : ℂ :=
  ∑ a ∈ (range q).filter (fun a => a.Coprime q), phase (-((m : ℝ) * ((a : ℝ) / q)))

/-! ### The truncated singular series `∑_{q ≤ Q} (μ(q)/φ(q))² c_q(m)` -/

/-- `b ↦ b · [b ∣ m]`. -/
noncomputable def dvdId (m : ℤ) : ArithmeticFunction ℝ :=
  ⟨fun b => if (b : ℤ) ∣ m then (b : ℝ) else 0, by simp⟩

lemma dvdId_apply (m : ℤ) (b : ℕ) : dvdId m b = if (b : ℤ) ∣ m then (b : ℝ) else 0 := rfl

lemma isMultiplicative_dvdId (m : ℤ) : (dvdId m).IsMultiplicative := by
  refine ⟨by simp [dvdId_apply], fun {a b} hab => ?_⟩
  simp only [dvdId_apply]
  have hiff : (a : ℤ) * (b : ℤ) ∣ m ↔ (a : ℤ) ∣ m ∧ (b : ℤ) ∣ m := by
    constructor
    · intro h; exact ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩
    · rintro ⟨h1, h2⟩; exact (Nat.isCoprime_iff_coprime.mpr hab).mul_dvd h1 h2
  by_cases h1 : (a : ℤ) ∣ m <;> by_cases h2 : (b : ℤ) ∣ m <;>
    simp [Nat.cast_mul, hiff, h1, h2]

/-- `r_m(q) = ∑_{d ∣ q} μ(d) (q/d) [q/d ∣ m]`; it equals the Ramanujan sum `c_q(m)` (`cq_eq_rr`). -/
noncomputable def rr (m : ℤ) : ArithmeticFunction ℝ :=
  ((moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) * dvdId m

lemma isMultiplicative_rr (m : ℤ) : (rr m).IsMultiplicative :=
  isMultiplicative_moebius.intCast.mul (isMultiplicative_dvdId m)

lemma rr_apply (m : ℤ) (q : ℕ) :
    rr m q = ∑ d ∈ q.divisors, ((moebius d : ℤ) : ℝ) * dvdId m (q / d) := by
  unfold rr
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun x y => ((moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) x * dvdId m y)]
  simp [intCoe_apply]

/-- The Ramanujan sum is real: `c_q(m) = r_m(q)`. -/
lemma cq_eq_rr {q : ℕ} (hq : 0 < q) (m : ℤ) : cq q m = ((rr m q : ℝ) : ℂ) := by
  unfold cq
  rw [aux_sum_coprime_eq_sum_divisors (by omega)
    (fun a : ℕ => phase (-((m : ℝ) * ((a : ℝ) / q)))), rr_apply]
  push_cast
  refine sum_congr rfl fun d hd => ?_
  congr 1
  obtain ⟨hdq, -⟩ := Nat.mem_divisors.mp hd
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have hde : q = d * (q / d) := (Nat.mul_div_cancel' hdq).symm
  set e := q / d with he
  have he0 : 0 < e := Nat.div_pos (Nat.le_of_dvd hq hdq) hd0
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have heR : (0 : ℝ) < e := by exact_mod_cast he0
  have hfun : ∀ s : ℕ, phase (-((m : ℝ) * ((d : ℝ) * (s : ℝ) / q))) =
      phase ((s : ℝ) * (-(m : ℝ) / e)) := by
    intro s; congr 1; rw [hde]; push_cast; field_simp
  simp_rw [hfun]
  rw [dvdId_apply]
  split_ifs with hdiv
  · obtain ⟨k, hk⟩ := hdiv
    have h1 : ∀ s : ℕ, phase ((s : ℝ) * (-(m : ℝ) / e)) = 1 := by
      intro s
      rw [show (s : ℝ) * (-(m : ℝ) / e) = ((-(s * k) : ℤ) : ℝ) by
        rw [hk]; push_cast; field_simp]
      exact ex_int _
    simp [h1]
  · rw [geom_ex_zero e _ ⟨-m, by field_simp; push_cast; ring⟩ ?_]
    · simp
    · rintro ⟨k, hk⟩
      apply hdiv
      refine ⟨-k, ?_⟩
      have : (m : ℝ) = (e : ℝ) * (-(k : ℝ)) := by
        field_simp at hk; linarith
      exact_mod_cast this

/-- The summand of the singular series, `g_m(q) = μ(q)² r_m(q)/φ(q)²`. -/
noncomputable def gS (m : ℤ) : ArithmeticFunction ℝ :=
  ⟨fun q => ((moebius q : ℤ) : ℝ) ^ 2 * rr m q / (q.totient : ℝ) ^ 2, by simp⟩

lemma gS_apply (m : ℤ) (q : ℕ) :
    gS m q = ((moebius q : ℤ) : ℝ) ^ 2 * rr m q / (q.totient : ℝ) ^ 2 := rfl

lemma isMultiplicative_gS (m : ℤ) : (gS m).IsMultiplicative := by
  refine ⟨by simp [gS_apply, (isMultiplicative_rr m).map_one], fun {a b} hab => ?_⟩
  simp only [gS_apply]
  rw [isMultiplicative_moebius.map_mul_of_coprime hab,
    (isMultiplicative_rr m).map_mul_of_coprime hab, Nat.totient_mul hab]
  push_cast; ring

lemma mq_sq_cq {q : ℕ} (hq : 0 < q) (m : ℤ) : mq q ^ 2 * cq q m = ((gS m q : ℝ) : ℂ) := by
  unfold mq; rw [cq_eq_rr hq, gS_apply]; push_cast; ring

/-- The truncated singular series is real. -/
lemma singular_sum_eq (Q : ℕ) (m : ℤ) :
    ∑ q ∈ Icc 1 Q, mq q ^ 2 * cq q m = ((∑ q ∈ Icc 1 Q, gS m q : ℝ) : ℂ) := by
  push_cast
  exact sum_congr rfl fun q hq => mq_sq_cq (by have := (mem_Icc.mp hq).1; omega) m

lemma gS_prime (m : ℤ) {p : ℕ} (hp : p.Prime) :
    gS m p = (if (p : ℤ) ∣ m then ((p : ℝ) - 1) else -1) / ((p : ℝ) - 1) ^ 2 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have h1 : dvdId m 1 = 1 := by simp [dvdId_apply]
  rw [gS_apply, moebius_apply_prime hp, Nat.totient_prime hp, rr_apply, Nat.Prime.sum_divisors hp,
    Nat.div_self hp.pos, Nat.div_one, moebius_apply_prime hp, moebius_apply_one, h1, dvdId_apply,
    Nat.cast_sub hp.one_lt.le]
  split_ifs with h <;> push_cast <;> ring

/-- The primes up to `Q`. -/
def primesTo (Q : ℕ) : Finset ℕ := (range (Q + 1)).filter Nat.Prime

lemma squarefree_prod_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Squarefree (∏ p ∈ P, p) := by
  classical
  induction P using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [prod_insert ha, Nat.squarefree_mul_iff]
      have hpa := hP a (mem_insert_self a s)
      refine ⟨Nat.Coprime.prod_right fun i hi => ?_, hpa.prime.squarefree,
        ih fun p hp => hP p (mem_insert_of_mem hp)⟩
      exact (Nat.coprime_primes hpa (hP i (mem_insert_of_mem hi))).mpr
        (fun h => ha (h ▸ hi))

/-- Euler product over the primes up to `Q`. -/
lemma euler_sum (Q : ℕ) (f : ArithmeticFunction ℝ) (hf : f.IsMultiplicative) :
    ∑ d ∈ (∏ p ∈ primesTo Q, p).divisors, f d = ∏ p ∈ primesTo Q, (1 + f p) := by
  have hP : ∀ p ∈ primesTo Q, p.Prime := fun p hp => (mem_filter.mp hp).2
  rw [← hf.prodPrimeFactors_one_add_of_squarefree (squarefree_prod_primes _ hP),
    Nat.primeFactors_prod hP]

lemma prod_primesTo_ne_zero (Q : ℕ) : ∏ p ∈ primesTo Q, p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hp => (mem_filter.mp hp).2.ne_zero

/-- Truncation: the sum over `q ≤ Q` is the sum over divisors `d ≤ Q` of the primorial. -/
lemma trunc_eq (m : ℤ) (Q : ℕ) :
    ∑ q ∈ Icc 1 Q, gS m q =
      ∑ d ∈ (∏ p ∈ primesTo Q, p).divisors.filter (· ≤ Q), gS m d := by
  symm
  refine Finset.sum_subset (fun d hd => ?_) (fun x hx hnot => ?_)
  · obtain ⟨hdiv, hle⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdiv, hle⟩
  · obtain ⟨hx1, hxQ⟩ := mem_Icc.mp hx
    by_contra hne
    apply hnot
    have hsq : Squarefree x := by
      by_contra hns
      apply hne
      rw [gS_apply, moebius_eq_zero_of_not_squarefree hns]; simp
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, prod_primesTo_ne_zero Q⟩, hxQ⟩
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpx : p ≤ x := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hpp⟩

end
end GRHApplications.Singular
