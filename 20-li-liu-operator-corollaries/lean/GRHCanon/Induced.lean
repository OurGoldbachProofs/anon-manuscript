module

public import GRHPillars.APProjection

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHCanon
noncomputable section
open GRHPillars Finset Real
open scoped Classical

namespace InductionBound

variable {q p : ℕ} (χ : DirichletCharacter ℂ q) {S : Finset ℕ}

/-- Exclude multiples of the primes in S. -/
def sifted (S : Finset ℕ) (n : ℕ) : ℂ :=
  if ∀ a ∈ S, ¬a ∣ n then χ n else 0

def siftedSum (S : Finset ℕ) (N : ℕ) : ℂ :=
  ∑ n ∈ Icc 1 N, sifted χ S n

theorem scale (hp : p.Prime) (hn : p ∉ S) (hs : ∀ a ∈ S, Nat.Prime a) (n : ℕ) :
    sifted χ S (p*n) = χ p * sifted χ S n := by
  have he : (∀ a ∈ S, ¬a ∣ p*n) ↔ ∀ a ∈ S, ¬a ∣ n := by
    constructor
    · exact fun h a ha hd => h a ha (dvd_mul_of_dvd_right hd _)
    intro h a ha hd
    rcases (hs a ha).dvd_mul.mp hd with hd|hd
    · exact hn ((Nat.prime_dvd_prime_iff_eq (hs a ha) hp).mp hd ▸ ha)
    exact h a ha hd
  simp only [sifted,he,Nat.cast_mul,map_mul]
  split <;> simp

theorem multiples (hp : p.Prime) (hn : p ∉ S) (hs : ∀ a ∈ S, Nat.Prime a) (N : ℕ) :
    χ p * siftedSum χ S (N/p) = ∑ n ∈ Icc 1 N with p ∣ n, sifted χ S n := by
  rw [siftedSum,mul_sum]
  refine sum_bij (fun n _ => p*n) ?_ (fun _ _ _ _ h => Nat.mul_left_cancel hp.pos h) ?_
    (fun n _ => (scale χ hp hn hs n).symm)
  · intro n h
    obtain ⟨hl,hu⟩ := mem_Icc.mp h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp.pos hl,
      (mul_comm p n).trans_le ((Nat.le_div_iff_mul_le hp.pos).mp hu)⟩,dvd_mul_right p n⟩
  intro m hm
  obtain ⟨h,⟨n,rfl⟩⟩ := mem_filter.mp hm
  obtain ⟨hl,hu⟩ := mem_Icc.mp h
  refine ⟨n,mem_Icc.mpr ⟨?_,(Nat.le_div_iff_mul_le hp.pos).mpr ((mul_comm n p).trans_le hu)⟩,rfl⟩
  by_contra! hz
  rw [show n = 0 by omega,mul_zero] at hl
  omega

/-- Inserting p subtracts a rescaled prefix with a different endpoint. -/
theorem insert_prime (hp : p.Prime) (hn : p ∉ S) (hs : ∀ a ∈ S, Nat.Prime a) (N : ℕ) :
    siftedSum χ (insert p S) N = siftedSum χ S N - χ p * siftedSum χ S (N/p) := by
  rw [multiples χ hp hn hs,siftedSum,siftedSum,sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  by_cases hd : p ∣ n <;> simp [sifted,hd]

theorem sieve {B : ℝ} (h : ∀ M : ℕ, ‖∑ n ∈ Icc 1 M, χ n‖ ≤ B)
    (hs : ∀ a ∈ S, Nat.Prime a) (N : ℕ) : ‖siftedSum χ S N‖ ≤ 2^S.card * B := by
  induction S using Finset.induction_on generalizing N with
  | empty => simpa [siftedSum,sifted] using h N
  | @insert p S hn ih =>
    obtain ⟨hp,ht⟩ := (forall_mem_insert _ _ _).mp hs
    rw [insert_prime χ hp hn ht,card_insert_of_notMem hn,pow_succ]
    refine (norm_sub_le _ _).trans ((add_le_add (ih ht N) ?_).trans_eq
      (show 2^S.card * B + 2^S.card * B = _ by ring))
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (ih ht _)

/-- Exactly the primes that are new at the induced level. -/
def extra (χ : DirichletCharacter ℂ q) := q.primeFactors \ χ.conductor.primeFactors

theorem extra_prime (p : ℕ) (hp : p ∈ extra χ) : p.Prime :=
  Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1

theorem induced [NeZero q] (n : ℕ) :
    sifted χ.primitiveCharacter (extra χ) n = χ n := by
  by_cases h : n.Coprime q
  · have he : ∀ p ∈ extra χ, ¬p ∣ n := by
      intro p hp
      exact (extra_prime χ p hp).coprime_iff_not_dvd.mp
        (h.symm.of_dvd_left (Nat.dvd_of_mem_primeFactors (mem_sdiff.mp hp).1))
    rw [sifted,ite_eq_left he]
    simpa only [Int.cast_natCast] using χ.primitiveCharacter_apply_of_isCoprime h.isCoprime
  rw [MulChar.apply_eq_zero_iff.mpr (show ¬ IsUnit (n:ZMod q) by
    rw [ZMod.isUnit_iff_coprime]; exact h),sifted]
  split
  · rename_i he
    obtain ⟨p,hp,hn,hq⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hd : p ∣ χ.conductor := by
      by_contra e
      exact he p (mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hq,NeZero.ne q⟩,
        fun h' => e (Nat.dvd_of_mem_primeFactors h')⟩) hn
    rw [MulChar.apply_eq_zero_iff,ZMod.isUnit_iff_coprime]
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hn,hd⟩
  · rfl

theorem product_dvd [NeZero q] :
    (∏ p ∈ extra χ, p) * χ.conductor ∣ q := by
  have hc : (∏ p ∈ extra χ, p).Coprime χ.conductor := by
    refine Nat.coprime_prod_left_iff.mpr fun p hp => (extra_prime χ p hp).coprime_iff_not_dvd.mpr
      (fun h => (mem_sdiff.mp hp).2 (Nat.mem_primeFactors.mpr
        ⟨extra_prime χ p hp,h,χ.conductor_ne_zero⟩))
  exact hc.mul_dvd_of_dvd_of_dvd
    ((prod_dvd_prod_of_subset _ _ id sdiff_subset).trans (Nat.prod_primeFactors_dvd q))
    χ.conductor_dvd_level

/-- Only the primes 2 and 3 are smaller than the squared loss 4. -/
theorem loss (hs : ∀ p ∈ S, Nat.Prime p) : 4^S.card ≤ 4 * ∏ p ∈ S, p := by
  have h (r : ℕ) : (∏ p ∈ S, if p = r then (2:ℕ) else 1) ≤ 2 := by
    rw [prod_ite_eq' S r (fun _ => (2:ℕ))]
    split <;> decide
  calc
    _ = ∏ _p ∈ S, (4:ℕ) := (prod_const _).symm
    _ ≤ ∏ p ∈ S, (if p = 2 then 2 else 1) * (if p = 3 then 2 else 1) * p := by
      refine prod_le_prod fun p hp => ?_
      have := (hs p hp).two_le
      split_ifs <;> omega
    _ ≤ _ := by
      rw [prod_mul_distrib,prod_mul_distrib]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (h 2) (h 3))

theorem absorb [NeZero q] :
    2^(extra χ).card * √(χ.conductor : ℝ) ≤ 2 * √(q:ℝ) := by
  have hd := Nat.le_of_dvd (NeZero.pos q) (product_dvd χ)
  have hu : 4^(extra χ).card * χ.conductor ≤ 4 * q :=
    (Nat.mul_le_mul_right _ (loss (extra_prime χ))).trans
      ((mul_assoc _ _ _).trans_le (Nat.mul_le_mul_left _ hd))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
    ← pow_mul,mul_comm (extra χ).card,pow_mul,show (2:ℝ)^2 = 4 by norm_num]
  exact_mod_cast hu

end InductionBound

open InductionBound

/-- Transfer any primitive prefix estimate to all nonprincipal characters.
The loss is independent of the number of prime factors of the modulus. -/
theorem induced_bound {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (q : ℕ), 2 ≤ q → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ N : ℕ, ‖∑ n ∈ Finset.Icc 1 N, χ n‖ ≤ C * Real.sqrt q * Real.log (Real.log (3 * (q:ℝ))))
    (q : ℕ) (hq : 2 ≤ q) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N, χ n‖ ≤ 2 * C * Real.sqrt q * Real.log (Real.log (3 * (q:ℝ))) := by
  have : NeZero q := ⟨by omega⟩
  have hne := χ.conductor_ne_zero
  have hn := mt DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hχ
  have hf : 2 ≤ χ.conductor := by omega
  have hqf : (χ.conductor:ℝ) ≤ q :=
    Nat.cast_le.mpr (Nat.le_of_dvd (by omega) χ.conductor_dvd_level)
  have hf' : (2:ℝ) ≤ χ.conductor := by exact_mod_cast hf
  have hl := one_le_log (show (4:ℝ) ≤ 3 * (χ.conductor:ℝ) by linarith)
  have ht : log (log (3 * (χ.conductor:ℝ))) ≤ log (log (3 * (q:ℝ))) :=
    log_le_log (by linarith) (log_le_log (by linarith) (by linarith))
  have he : (∑ n ∈ Icc 1 N, χ n) = siftedSum χ.primitiveCharacter (extra χ) N :=
    sum_congr rfl (fun n _ => (induced χ n).symm)
  rw [he]
  refine (sieve χ.primitiveCharacter
    (h χ.conductor hf _ χ.primitiveCharacter_isPrimitive) (extra_prime χ) N).trans ?_
  have h0 := log_nonneg hl
  calc
    _ = C * (2^(extra χ).card * √(χ.conductor:ℝ)) * log (log (3 * (χ.conductor:ℝ))) := by ring
    _ ≤ C * (2 * √(q:ℝ)) * log (log (3 * (q:ℝ))) := by have := absorb χ; gcongr
    _ = _ := by ring

end
end GRHCanon
