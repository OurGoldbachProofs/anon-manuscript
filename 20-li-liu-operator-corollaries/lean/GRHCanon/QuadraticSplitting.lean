module

public import GRHCanon.QuadraticLeast
public import GRHPillars.PiLi

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHCanon
noncomputable section
open GRHPillars GRHApex GRHDeep NumberField Finset Real
open ArithmeticFunction (vonMangoldt vonMangoldt_apply_prime vonMangoldt_nonneg vonMangoldt_sum)
open scoped Classical

variable (K : Type*) [Field K] [NumberField K]

/-- Rational primes up to x with two distinct ideals of norm p. -/
def splitPrimes (x : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊x⌋₊).filter fun p => (IQ.ideals K p).ncard = 2

/-- Rational primes up to x with no ideal of norm p. -/
def inertPrimes (x : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊x⌋₊).filter fun p => (IQ.ideals K p).ncard = 0

/-- The primes dividing the absolute discriminant, counted once each. -/
def ramifiedPrimes (d : ℕ) (x : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊x⌋₊).filter fun p => p ∣ d

namespace Splitting

variable {d : ℕ} {x : ℝ}

theorem ramified_bound (d : ℕ) [NeZero d] (x : ℝ) :
    ((ramifiedPrimes d x).card : ℝ) ≤ 2 * log d := by
  have hs : ramifiedPrimes d x ⊆ d.divisors :=
    fun p hp => Nat.mem_divisors.mpr ⟨(mem_filter.mp hp).2,NeZero.ne d⟩
  have ht : ∑ _p ∈ ramifiedPrimes d x, (1:ℝ)/2 ≤ log d := by
    refine (sum_le_sum (g := vonMangoldt) ?_).trans ?_
    · intro p hp
      have hpr := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
      rw [vonMangoldt_apply_prime hpr]
      exact le_trans (by linarith only [log_two_gt_d9] : (1:ℝ)/2 ≤ log 2)
        (log_le_log (by norm_num) (by exact_mod_cast hpr.two_le))
    · exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => vonMangoldt_nonneg)).trans_eq
        vonMangoldt_sum
  rw [sum_const,nsmul_eq_mul] at ht
  linarith only [ht]

/-- Pointwise counting identities. The ramified prime contributes
one ideal and is absent from both counting functions. -/
theorem indicators (h : Module.finrank ℚ K = 2) (hd : discr K = -(d:ℤ))
    (χ : DirichletCharacter ℂ d) (hc : ∀ p : ℕ, p.Prime → χ p = (primeSymbol (-(d:ℤ)) p : ℂ))
    (p : ℕ) (hp : p.Prime) :
    2 * (if (IQ.ideals K p).ncard = 2 then (1:ℝ) else 0) =
        1 - (if p ∣ d then 1 else 0) + (χ p).re ∧
    2 * (if (IQ.ideals K p).ncard = 0 then (1:ℝ) else 0) =
        1 - (if p ∣ d then 1 else 0) - (χ p).re := by
  have hi : ((IQ.ideals K p).ncard : ℂ) = 1 + χ p := by
    rw [hc p hp,← hd]
    exact prime_ideal_count K h p hp
  have hz : p ∣ d ↔ χ p = 0 := by
    rw [MulChar.apply_eq_zero_iff,ZMod.isUnit_iff_coprime,hp.coprime_iff_not_dvd,not_not]
  rw [hc p hp] at hi hz ⊢
  rcases values (-(d:ℤ)) p with h0|h1|hm
  · rw [h0,Int.cast_zero,add_zero] at hi
    have hcard : (IQ.ideals K p).ncard = 1 := by exact_mod_cast hi
    norm_num [hcard,hz,h0]
  · rw [h1,Int.cast_one,one_add_one_eq_two] at hi
    have hcard : (IQ.ideals K p).ncard = 2 := by exact_mod_cast hi
    norm_num [hcard,hz,h1]
  · rw [hm,Int.cast_neg,Int.cast_one,add_neg_cancel,Nat.cast_eq_zero] at hi
    norm_num [hi,hz,hm]

theorem identities (h : Module.finrank ℚ K = 2) (hd : discr K = -(d:ℤ))
    (χ : DirichletCharacter ℂ d) (hc : ∀ p : ℕ, p.Prime → χ p = (primeSymbol (-(d:ℤ)) p : ℂ))
    (x : ℝ) :
    2 * ((splitPrimes K x).card : ℝ) =
      Nat.primeCounting ⌊x⌋₊ - ((ramifiedPrimes d x).card : ℝ) +
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, χ p).re ∧
    2 * ((inertPrimes K x).card : ℝ) =
      Nat.primeCounting ⌊x⌋₊ - ((ramifiedPrimes d x).card : ℝ) -
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, χ p).re := by
  have hi (p : ℕ) (hp : p ∈ Nat.primesLE ⌊x⌋₊) :=
    indicators K h hd χ hc p (Nat.mem_primesLE.mp hp).2
  have hs := sum_congr rfl (fun p hp => (hi p hp).1)
  have ht := sum_congr rfl (fun p hp => (hi p hp).2)
  simp only [← mul_sum,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,
    sum_boole,Nat.primesLE_card_eq_primeCounting,← Complex.re_sum] at hs ht
  exact ⟨hs,ht⟩

theorem counts [NeZero d] (hg : PrimitiveGRH) (h : Module.finrank ℚ K = 2) (hd : discr K = -(d:ℤ))
    (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1)
    (hc : ∀ p : ℕ, p.Prime → χ p = (primeSymbol (-(d:ℤ)) p : ℂ)) (hx : 4 ≤ x) :
    |((splitPrimes K x).card : ℝ) - (∫ t in 2..x, 1 / log t) / 2| ≤
      2 * 10^18 * √x * log (3 * (d:ℝ) * x) ∧
    |((inertPrimes K x).card : ℝ) - (∫ t in 2..x, 1 / log t) / 2| ≤
      2 * 10^18 * √x * log (3 * (d:ℝ) * x) := by
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast Nat.pos_of_neZero d
  have hl : log x ≤ log (3 * (d:ℝ) * x) :=
    log_le_log (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith))
  have hp : 1 ≤ log (3 * (d:ℝ) * x) := (one_le_log hx).trans hl
  have ht : 1 ≤ √x := one_le_sqrt.mpr (by linarith)
  have hm := le_mul_of_one_le_left (show 0 ≤ log (3 * (d:ℝ) * x) by linarith) ht
  have hr : ((ramifiedPrimes d x).card : ℝ) ≤ 2 * (√x * log (3 * (d:ℝ) * x)) := by
    refine (ramified_bound d x).trans (mul_le_mul_of_nonneg_left (le_trans ?_ hm) (by norm_num))
    exact log_le_log (by linarith) (by nlinarith)
  have hr0 := Nat.cast_nonneg (α := ℝ) (ramifiedPrimes d x).card
  have hC : piLiConstant ≤ 33 * 10^17 := by
    unfold piLiConstant
    linarith only [psiConstant_le]
  have hπ := (proved_pi_li hg x hx).trans (show piLiConstant * √x * log x ≤
    33 * 10^17 * √x * log (3 * (d:ℝ) * x) by
      have := one_le_log hx
      have := piLiConstant_pos
      gcongr)
  have hc' := (Complex.abs_re_le_norm _).trans (prime_character_sum hg χ hχ hx)
  obtain ⟨hs,hi⟩ := identities K h hd χ hc x
  obtain ⟨hl₁,hl₂⟩ := abs_le.mp hπ
  obtain ⟨hc₁,hc₂⟩ := abs_le.mp hc'
  constructor <;> apply abs_le.mpr <;> constructor <;>
    linarith only [hr,hr0,hs,hi,hl₁,hl₂,hc₁,hc₂,hm,hp]

end Splitting

/-- Split and inert counts for every negative fundamental discriminant,
with the logarithmic integral normalized to vanish at 2. -/
theorem quadratic_splitting (hg : PrimitiveGRH) (d : ℕ) [NeZero d]
    (hd : Int.IsFundamentalDiscr (-(d:ℤ))) (x : ℝ) (hx : 4 ≤ x) :
    |((splitPrimes (ImaginaryField d) x).card : ℝ) - (∫ t in 2..x, 1 / log t) / 2| ≤
      2 * 10^18 * √x * log (3 * (d:ℝ) * x) ∧
    |((inertPrimes (ImaginaryField d) x).card : ℝ) - (∫ t in 2..x, 1 / log t) / 2| ≤
      2 * 10^18 * √x * log (3 * (d:ℝ) * x) := by
  obtain ⟨χ,hχ,hc,_,_⟩ := fundamental_zeta d hd
  exact Splitting.counts _ hg (imaginary_degree d) (imaginary_discriminant d hd) χ hχ hc hx

/-- The same bounds intrinsically in an arbitrary imaginary quadratic field. -/
theorem quadratic_splitting_intrinsic (hg : PrimitiveGRH) [IsTotallyComplex K]
    (h : Module.finrank ℚ K = 2) (x : ℝ) (hx : 4 ≤ x) :
    |((splitPrimes K x).card : ℝ) - (∫ t in 2..x, 1 / log t) / 2| ≤
      2 * 10^18 * √x * log (3 * ((discr K).natAbs:ℝ) * x) ∧
    |((inertPrimes K x).card : ℝ) - (∫ t in 2..x, 1 / log t) / 2| ≤
      2 * 10^18 * √x * log (3 * ((discr K).natAbs:ℝ) * x) := by
  have hd := IQ.negative_discr K h
  have h2 := (IQ.discr_size K h hd).1
  have : NeZero (discr K).natAbs := ⟨by omega⟩
  obtain ⟨χ,hχ,hc,_,_⟩ := imaginary_quadratic_zeta K h hd
  exact Splitting.counts K hg h hd χ hχ hc hx

end
end GRHCanon
