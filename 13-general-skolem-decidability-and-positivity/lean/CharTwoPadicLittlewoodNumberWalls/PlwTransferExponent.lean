module

public import CharTwoPadicLittlewoodNumberWalls.PlwTransfer
public import Mathlib.RingTheory.HahnSeries.Multiplication
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import Mathlib.Data.Int.Interval

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section

namespace Plw

variable {K : Type*} [Field K]

/-- Hahn series on ℤ are formal Laurent series. The local parameter is t⁻¹. -/
def atInfinity : Polynomial K →+* HahnSeries ℤ K :=
  Polynomial.eval₂RingHom HahnSeries.C (HahnSeries.single (-1) 1)

/-- The unique strictly fractional series with t^(-n-1) coefficient L(X^n). -/
def fractionalSeries (L : Polynomial K →ₗ[K] K) : HahnSeries ℤ K where
  coeff z := if 0 < z then L (Polynomial.X ^ (z.toNat - 1)) else 0
  isPWO_support' := by
    apply Set.IsWF.isPWO
    apply BddBelow.isWF
    refine ⟨0, fun z hz => ?_⟩
    by_contra! h
    exact hz (ite_eq_right (not_lt.mpr h.le))

theorem fractional_coeff (L : Polynomial K →ₗ[K] K) (n : ℕ) :
    (fractionalSeries L).coeff (n+1 : ℤ) = L (Polynomial.X ^ n) := by
  change (if 0 < (n+1 : ℤ) then L (Polynomial.X ^ ((n+1 : ℤ).toNat - 1)) else 0) = _
  rw [ite_eq_left (by omega), show (n+1 : ℤ).toNat - 1 = n by omega]

theorem fractional_nonpos (L : Polynomial K →ₗ[K] K) {z : ℤ} (hz : z ≤ 0) :
    (fractionalSeries L).coeff z = 0 :=
  ite_eq_right (not_lt.mpr hz)

theorem infinity_monomial (a : K) (j : ℕ) :
    atInfinity (Polynomial.C a * Polynomial.X ^ j) = HahnSeries.single (-(j : ℤ)) a := by
  rw [map_mul, map_pow]
  have hC : atInfinity (Polynomial.C a) = HahnSeries.single 0 a := by
    simp [atInfinity, HahnSeries.C_apply]
  have hX : atInfinity (Polynomial.X : Polynomial K) = HahnSeries.single (-1) 1 := by
    simp [atInfinity]
  rw [hC, hX, HahnSeries.single_pow, HahnSeries.single_mul_single]
  simp

theorem fractional_multiply (L : Polynomial K →ₗ[K] K) (Q : Polynomial K) (n : ℕ) :
    (atInfinity Q * fractionalSeries L).coeff (n+1 : ℤ) = L (Q * Polynomial.X ^ n) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, add_mul, HahnSeries.coeff_add, hp, hq, add_mul, map_add]
  | monomial j a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, infinity_monomial, HahnSeries.coeff_single_mul,
      show (n+1 : ℤ) - -(j : ℤ) = ((j+n : ℕ) : ℤ)+1 by omega, fractional_coeff,
      Polynomial.C_mul', smul_mul_assoc, map_smul, smul_eq_mul, pow_add]

/-- A coefficient at depth n+1 witnesses
deg Q − v_P(Q) deg P + deg {QΘ} ≥ −C. -/
def exponentBound (P : Polynomial K) (Θ : HahnSeries ℤ K) (C : ℕ) : Prop :=
  ∀ Q : Polynomial K, Q ≠ 0 →
    ∃ n : ℕ, n + multiplicity P Q * P.natDegree < Q.natDegree + C ∧
      (atInfinity Q * Θ).coeff (n+1 : ℤ) ≠ 0

variable (P : Polynomial K) (hP : 0 < P.natDegree) (S : ℕ → K)

include hP in
theorem shifts_iff_exponent (L : Polynomial K →ₗ[K] K) (C : ℕ) :
    PBounded P L C ↔ exponentBound P (fractionalSeries L) C := by
  constructor
  · intro h Q hQ
    obtain ⟨R, hR⟩ := pow_multiplicity_dvd P Q
    have hr : R ≠ 0 := fun h => hQ (hR.trans (by rw [h, mul_zero]))
    have he : Q.natDegree = multiplicity P Q * P.natDegree + R.natDegree := by
      conv_lhs => rw [hR, Polynomial.natDegree_mul
        (pow_ne_zero _ (positiveDegree_ne_zero hP)) hr, Polynomial.natDegree_pow]
    obtain ⟨n, hn, hz⟩ := h (multiplicity P Q) R hr
    refine ⟨n, by omega, ?_⟩
    rw [fractional_multiply, hR]
    exact hz
  intro h s Q hQ
  have hnz := mul_ne_zero (pow_ne_zero s (positiveDegree_ne_zero hP)) hQ
  obtain ⟨n, hn, hz⟩ := h _ hnz
  have hf := FiniteMultiplicity.of_not_isUnit (Polynomial.not_isUnit_of_natDegree_pos P hP) hnz
  have he := Nat.mul_le_mul_right P.natDegree
    (hf.pow_dvd_iff_le_multiplicity.mp (dvd_mul_right (P ^ s) Q))
  rw [Polynomial.natDegree_mul (pow_ne_zero _ (positiveDegree_ne_zero hP)) hQ,
    Polynomial.natDegree_pow] at hn
  rw [fractional_multiply] at hz
  exact ⟨n, by omega, hz⟩

theorem robertson_exponent (C : ℕ) :
    exponentBound P (fractionalSeries (substituted P hP S)) C ↔
      Bounded S (C / P.natDegree) :=
  (shifts_iff_exponent P hP _ _).symm.trans (transfer_exact P hP S C)

theorem robertson_irreducible (hp : Irreducible P) (B : ℕ) :
    let h := Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hp)
    exponentBound P (fractionalSeries (substituted P h S)) (B * P.natDegree) ↔ Bounded S B := by
  intro h
  rw [robertson_exponent, Nat.mul_div_cancel _ h]

end Plw

end
