module

public import GRHSynthesis.CyclotomicCharacters
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesis
noncomputable section
open NumberField Ideal DirichletCharacter IsCyclotomicExtension.Rat Finset
open scoped Classical

variable (K : Type*) [Field K] [NumberField K]

/-- The local factor is indexed by the actual prime ideals in the ring
of integers lying over p, each with its own absolute ideal norm. -/
def idealFactor (p : Nat.Primes) (s : ℂ) : ℂ :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  ∏ P : primesOver (span {(p.val:ℤ)}) (𝓞 K), (1 - (absNorm P.val : ℂ) ^ (-s))⁻¹

/-- Rational-prime grouping of the prime ideal Euler product. -/
def idealEuler (s : ℂ) : ℂ := ∏' p : Nat.Primes, idealFactor K p s

variable (q : ℕ) [NeZero q] [IsCyclotomicExtension {q} ℚ K]

namespace Cyclo

local notation "𝔭" p => (span {(p : ℤ)} : Ideal ℤ)

theorem degrees {p m k : ℕ} [hp : Fact p.Prime] (hq : q = p^k*m) (hm : ¬ p ∣ m) :
    (𝔭 p).inertiaDegIn (𝓞 K) = orderOf (p : ZMod m) ∧
    (𝔭 p).ramificationIdxIn (𝓞 K) = (p^k).totient := by
  cases k with
  | zero =>
    rw [pow_zero,one_mul] at hq
    subst m
    rw [pow_zero,Nat.totient_one]
    exact ⟨inertiaDegIn_eq_of_not_dvd p K hm,ramificationIdxIn_eq_of_not_dvd p K hm⟩
  | succ k =>
    rw [Nat.totient_prime_pow_succ hp.out]
    exact ⟨inertiaDegIn_eq q K hq hm,ramificationIdxIn_eq q K hq hm⟩

theorem split_data {p m k : ℕ} [hp : Fact p.Prime] (hq : q = p^k*m) (hc : p.Coprime m) :
    (primesOver (𝔭 p) (𝓞 K)).ncard * orderOf (p : ZMod m) = m.totient ∧
    ∀ P : primesOver (𝔭 p) (𝓞 K), absNorm P.val = p ^ orderOf (p : ZMod m) := by
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {q} ℚ K
  obtain ⟨hf,he⟩ := degrees K q hq (hp.out.coprime_iff_not_dvd.mp hc)
  constructor
  · have h := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn (𝔭 p) (𝓞 K) Gal(K/ℚ)
    rw [IsGaloisGroup.card_eq_finrank Gal(K/ℚ) ℚ K, finrank q K, he, hf,
      show q.totient = (p^k).totient * m.totient by rw [hq,Nat.totient_mul (hc.pow_left k)],
      mul_left_comm] at h
    exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr (pow_pos hp.out.pos _)) h
  · intro P
    have : P.val.IsPrime := P.property.1
    have : P.val.LiesOver (𝔭 p) := P.property.2
    rw [← hf,inertiaDegIn_eq_inertiaDeg (𝔭 p) P.val Gal(K/ℚ),pow_inertiaDeg]

/-- This includes p dividing q, including pure prime power levels. -/
theorem local_identity (p : Nat.Primes) {s : ℂ} (hs : 1 < s.re) :
    idealFactor K p s =
      ∏ χ : DirichletCharacter ℂ q, (1 - χ.primitiveCharacter p * (p : ℂ)^(-s))⁻¹ := by
  let m := q / p.val ^ q.factorization p.val
  have : NeZero m := ⟨(Nat.ordCompl_pos p.val (NeZero.ne q)).ne'⟩
  have : Fact p.val.Prime := ⟨p.property⟩
  have hc : p.val.Coprime m := Nat.coprime_ordCompl p.property (NeZero.ne q)
  obtain ⟨hg,hn⟩ := split_data K q (Nat.ordProj_mul_ordCompl_eq_self q p.val).symm hc
  have hz : ‖(p:ℂ)^(-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos p.property.pos,Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.property.one_lt) (by linarith)
  rw [remove_ramification p.property (show m = _ from rfl),orthogonal_factor hc hg hz]
  unfold idealFactor
  rw [← Set.fintypeCard_eq_ncard,← card_univ, ← prod_const]
  refine prod_congr rfl fun P _ => ?_
  rw [hn P,Nat.cast_pow,← Complex.natCast_cpow_natCast_mul,Complex.cpow_nat_mul]

end Cyclo

variable {q}

/-- Primitive L-function attached to a possibly induced character. -/
def primitiveL (χ : DirichletCharacter ℂ q) (s : ℂ) :=
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  χ.primitiveCharacter.LFunction s

variable (q)

/-- Convergence of the ideal Euler product, with its value. -/
theorem cyclotomic_hasProd (s : ℂ) (hs : 1 < s.re) :
    HasProd (fun p => idealFactor K p s) (∏ χ : DirichletCharacter ℂ q, primitiveL χ s) := by
  have h (χ : DirichletCharacter ℂ q) (_ : χ ∈ univ) :
      HasProd (fun p : Nat.Primes => (1 - χ.primitiveCharacter p * (p:ℂ)^(-s))⁻¹)
        (primitiveL χ s) := by
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    unfold primitiveL
    rw [LFunction_eq_LSeries _ hs]
    exact LSeries_eulerProduct_hasProd _ hs
  exact (hasProd_prod h).congr_fun fun p => Cyclo.local_identity K q p hs

theorem cyclotomic_zeta (s : ℂ) (hs : 1 < s.re) :
    idealEuler K s = ∏ χ : DirichletCharacter ℂ q, primitiveL χ s :=
  (cyclotomic_hasProd K q s hs).tprod_eq

end
end GRHSynthesis
