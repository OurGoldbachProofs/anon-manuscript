module
public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveRothLehmerAndPisot
noncomputable section
open Polynomial Finset Matrix Real

lemma dob_frob_dvd {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    (a : R) (f : ℤ[X]) (hf : aeval a f = 0) : (p : R) ∣ aeval (a ^ p) f := by
  let J := Ideal.span ({(p : R)} : Set R)
  let q := (Ideal.Quotient.mk J).toIntAlgHom
  have h : q (aeval (a ^ p) f) = 0 := by
    cases subsingleton_or_nontrivial (R ⧸ J) with
    | inl h => exact Subsingleton.elim _ _
    | inr h =>
      have : Fact p.Prime := ⟨hp⟩
      have : CharP (R ⧸ J) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
        rw [← map_natCast (Ideal.Quotient.mk J) p, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_span_singleton.mpr dvd_rfl)
      let u := (frobenius (R ⧸ J) p).toIntAlgHom
      rw [← aeval_algHom_apply q, map_pow, show q a ^ p = u (q a) from rfl,
        aeval_algHom_apply, aeval_algHom_apply, hf, map_zero, map_zero]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)

variable {K : Type*} [Field K] [Algebra ℚ K] 
variable {d : ℕ}

structure DobRoots (K : Type*) [Field K] [Algebra ℚ K] (d : ℕ) where
  z : Fin d → K
  distinct : Function.Injective z
  nonzero : ∀ i, z i ≠ 0
  free : ∀ i, Function.Injective (fun n : ℕ => z i ^ n)
  integral : ∀ i, IsIntegral ℤ (z i)
  orbit : ∀ i j, ∃ σ : K ≃ₐ[ℚ] K, σ (z i) = z j
  stable : ∀ σ : K ≃ₐ[ℚ] K, ∃ u : Equiv.Perm (Fin d), ∀ i, σ (z i) = z (u i)
  poly : ℤ[X]
  factors : ∀ y : K, aeval y poly = ∏ i, (y - z i)

lemma dob_fixed [FiniteDimensional ℚ K] [IsGalois ℚ K] (e : K →ₐ[ℚ] ℂ) {b : K} (hb : b ≠ 0) (hi : IsIntegral ℤ b)
    (hg : ∀ σ : K ≃ₐ[ℚ] K, σ b = b) : 1 ≤ ‖e b‖ := by
  obtain ⟨r, rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed b).mpr hg
  obtain ⟨m, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_algebraMap_iff.mp hi)
  have h : m ≠ 0 := by intro hm; simp [hm] at hb
  change 1 ≤ ‖e (algebraMap ℚ K (m : ℚ))‖
  rw [map_intCast, map_intCast, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs h

variable (a : DobRoots K d)
lemma dob_separate [FiniteDimensional ℚ K] {i j : Fin d} {p q : ℕ} (h : a.z i ^ p = a.z j ^ q) : p = q := by
  obtain ⟨σ, hσ⟩ := a.orbit j i
  have H : ∀ n : ℕ, (σ ^ n) (a.z j ^ p ^ n) = a.z j ^ q ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ σ, AlgEquiv.mul_apply, pow_succ p, mul_comm (p ^ n), pow_mul, map_pow σ, map_pow σ, hσ, h, ← pow_mul,
        mul_comm q, pow_mul, map_pow, ih, ← pow_mul, pow_succ q]
  have h' := H (orderOf σ)
  rw [pow_orderOf_eq_one] at h'
  exact Nat.pow_left_injective (orderOf_pos σ).ne' (a.free j h')

def dobGap (u v : K) : K := by
  classical
  exact if u = v then (1 : K) else u - v

lemma dob_gap_ne {F : Type*} [Field F] (u v : F) : dobGap u v ≠ 0 := by
  by_cases h : u = v <;> simp [dobGap, h, sub_eq_zero]

def dobRes (p q : ℕ) := ∏ i, ∏ j, dobGap (a.z i ^ p) (a.z j ^ q)

lemma dob_res_ne (p q : ℕ) : dobRes a p q ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => prod_ne_zero_iff.mpr fun _ _ => dob_gap_ne _ _

lemma dob_res_fixed (p q : ℕ) (σ : K ≃ₐ[ℚ] K) : σ (dobRes a p q) = dobRes a p q := by
  obtain ⟨u, hu⟩ := a.stable σ
  unfold dobRes
  rw [map_prod]
  refine Fintype.prod_equiv u _ _ (fun i => ?_)
  rw [map_prod]
  refine Fintype.prod_equiv u _ _ (fun j => ?_)
  have h (x y : K) : σ (dobGap x y) = dobGap (σ x) (σ y) := by
    by_cases he : x = y
    · simp [dobGap, he]
    · simp [dobGap, he, show σ x ≠ σ y from (σ.injective.ne he)]
  rw [h, map_pow, map_pow, hu, hu]

lemma dob_res_integral (p q : ℕ) : IsIntegral ℤ (dobRes a p q) := by
  refine IsIntegral.prod _ fun i _ => IsIntegral.prod _ fun j _ => ?_
  unfold dobGap
  split
  · exact isIntegral_one
  · exact ((a.integral i).pow _).sub ((a.integral j).pow _)

lemma dob_frob_integral [CharZero K] {p : ℕ} (hp : p.Prime) (i : Fin d) :
    IsIntegral ℤ (aeval (a.z i ^ p) a.poly / (p : K)) := by
  let B := integralClosure ℤ K
  let y : B := ⟨a.z i, a.integral i⟩
  have h : aeval y a.poly = 0 := by
    apply (show Function.Injective B.val from Subtype.val_injective)
    rw [← aeval_algHom_apply, map_zero, show B.val y = a.z i from rfl, a.factors]
    exact prod_eq_zero (mem_univ i) (sub_self _)
  obtain ⟨b, hb⟩ := dob_frob_dvd hp y a.poly h
  have h' := congrArg B.val hb
  rw [← aeval_algHom_apply, map_pow, map_mul, map_natCast, show B.val y = a.z i from rfl] at h'
  have h0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [h', mul_div_cancel_left₀ _ h0]
  exact b.property

lemma dob_res_dvd [CharZero K] [FiniteDimensional ℚ K] {p : ℕ} (hp : p.Prime) :
    IsIntegral ℤ (dobRes a p 1 / (p : K)^d) := by
  have h : dobRes a p 1 = ∏ i, aeval (a.z i ^ p) a.poly := by
    refine prod_congr rfl fun i _ => ?_
    rw [a.factors]
    refine prod_congr rfl fun j _ => ?_
    have h : a.z i ^ p ≠ a.z j ^ 1 := fun he => hp.ne_one (dob_separate a he)
    simp only [dobGap, ite_eq_right h, pow_one]
  rw [h, show (p : K) ^ d = ∏ _ : Fin d, (p : K) by simp, ← prod_div_distrib]
  exact IsIntegral.prod _ fun i _ => dob_frob_integral a hp i

variable (e : K →ₐ[ℚ] ℂ)
def dobPair (p q : ℕ) : ℝ := ∑ i, ∑ j, log ‖e (a.z i ^ p) - e (a.z j ^ q)‖

lemma dob_pair_log (p q : ℕ) : dobPair a e p q = log ‖e (dobRes a p q)‖ := by
  unfold dobPair dobRes
  have h (x y : K) : log ‖e (dobGap x y)‖ = log ‖e x - e y‖ := by
    by_cases he : x = y <;> simp [dobGap, he]
  have ne (x y : K) : e (dobGap x y) ≠ 0 := by
    rw [← map_zero e]; exact e.injective.ne (dob_gap_ne x y)
  rw [map_prod, norm_prod, Real.log_prod]
  · refine sum_congr rfl fun i _ => ?_
    rw [map_prod, norm_prod, Real.log_prod (fun _ _ => norm_ne_zero_iff.mpr (ne _ _))]
    simp_rw [h]
  · intro i _
    rw [map_prod]
    exact norm_ne_zero_iff.mpr (prod_ne_zero_iff.mpr fun _ _ => ne _ _)

variable [FiniteDimensional ℚ K] [IsGalois ℚ K]
lemma dob_pair_nonneg (p q : ℕ) : 0 ≤ dobPair a e p q := by
  rw [dob_pair_log]
  exact Real.log_nonneg (dob_fixed e (dob_res_ne a p q)
    (dob_res_integral a p q) (dob_res_fixed a p q))

theorem dob_pair_prime [CharZero K] {p : ℕ} (hp : p.Prime) :
    (d : ℝ) * log p ≤ dobPair a e p 1 := by
  have h0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h := dob_fixed e (div_ne_zero (dob_res_ne a p 1) (pow_ne_zero d h0))
    (dob_res_dvd a hp) (fun σ => by rw [map_div₀, dob_res_fixed, map_pow, map_natCast])
  rw [map_div₀, map_pow, map_natCast, norm_div, norm_pow, Complex.norm_natCast,
    one_le_div (by exact pow_pos (by exact_mod_cast hp.pos) d)] at h
  rw [dob_pair_log, ← Real.log_pow]
  exact Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) d) h

#print axioms dob_frob_dvd
#print axioms dob_fixed
#print axioms dob_separate
#print axioms dob_gap_ne
#print axioms dob_res_ne
#print axioms dob_res_fixed
#print axioms dob_res_integral
#print axioms dob_frob_integral
#print axioms dob_res_dvd
#print axioms dob_pair_log
#print axioms dob_pair_nonneg
#print axioms dob_pair_prime

end
end EffectiveRothLehmerAndPisot
