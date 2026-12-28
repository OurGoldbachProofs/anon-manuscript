import ZariskiCancellationCharZeroDimThree.ZczLIntegral
import ZariskiCancellationCharZeroDimThree.ZczLBase
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]
variable {D : Derivation k A A} {B : Subalgebra k A}

/-- Common denominator on a principal chart. The presentation needs no
independence or smoothness hypothesis. -/
theorem chart_clear {a d u : B} {b c : A}
    (h : (a : A) * c = (u : A) + (d : A) * b)
    (hg : Algebra.adjoin k ((B : Set A) ∪ {b, c}) = ⊤) (x : A) :
    ∃ n : ℕ, ∃ p : Polynomial B, (a : A) ^ n * x = Polynomial.aeval b p := by
  have hx : x ∈ Algebra.adjoin k ((B : Set A) ∪ {b, c}) := by rw [hg]; exact Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with hy | hy
    · exact ⟨0, Polynomial.C ⟨y, hy⟩, by rw [pow_zero, one_mul, Polynomial.aeval_C]; rfl⟩
    · rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact ⟨0, Polynomial.X, by rw [pow_zero, one_mul, Polynomial.aeval_X]⟩
      · refine ⟨1, Polynomial.C u + Polynomial.C d * Polynomial.X, ?_⟩
        rw [pow_one, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
          Polynomial.aeval_C, h]
        rfl
  | algebraMap r =>
    exact ⟨0, Polynomial.C (algebraMap k B r), by rw [pow_zero, one_mul, Polynomial.aeval_C]; rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨i, p, hp⟩ := hx
    obtain ⟨j, q, hq⟩ := hy
    refine ⟨i + j, Polynomial.C (a ^ j) * p + Polynomial.C (a ^ i) * q, ?_⟩
    rw [map_add, map_mul, map_mul, ← hp, ← hq, Polynomial.aeval_C, Polynomial.aeval_C,
      Subalgebra.algebraMap_apply, Subalgebra.algebraMap_apply, Subalgebra.coe_pow,
      Subalgebra.coe_pow, pow_add]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨i, p, hp⟩ := hx
    obtain ⟨j, q, hq⟩ := hy
    exact ⟨i + j, p * q, by rw [map_mul, ← hp, ← hq, pow_add]; ring⟩

theorem chart_chain (hB : B ≤ lndKer D) (b : A) (p : Polynomial B) :
    D (Polynomial.aeval b p) = Polynomial.aeval b p.derivative * D b := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, Polynomial.derivative_C, map_zero, zero_mul]
    exact hB a.property
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, Polynomial.derivative_add, map_add, add_mul]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, D.leibniz, ih,
      Polynomial.derivative_mul (g := Polynomial.X), Polynomial.derivative_X, mul_one,
      map_add, map_mul _ _ Polynomial.X, Polynomial.aeval_X, smul_eq_mul, smul_eq_mul]
    ring

variable [CharZero k]

theorem chart_injective [IsDomain A] (hB : B ≤ lndKer D) {b : A} (hb : D b ≠ 0) :
    Function.Injective (Polynomial.aeval (R := B) b) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (Polynomial.derivative^[n]) p = 0 :=
    ⟨p.natDegree + 1, Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self _)⟩
  induction n generalizing p with
  | zero => exact hn
  | succ n ih =>
    have hz : Polynomial.aeval b p.derivative * D b = 0 := by
      rw [← chart_chain hB, hp, map_zero]
    have hd : p.derivative = 0 := ih _ ((mul_eq_zero.mp hz).resolve_right hb) hn
    have hc := lnd_polynomial_constant k _ hd
    rw [hc, Polynomial.aeval_C, Subalgebra.algebraMap_apply] at hp
    exact hc.trans (by rw [show p.coeff 0 = 0 from Subtype.ext hp, map_zero])

/-- A constant for the derivation has no dependence on the moving
coordinate b after clearing a power of a. -/
theorem chart_fixed [IsDomain A] {a d u : B} {b c x : A} (hB : B ≤ lndKer D)
    (hb : D b ≠ 0) (hx : D x = 0) (h : (a : A) * c = (u : A) + (d : A) * b)
    (hg : Algebra.adjoin k ((B : Set A) ∪ {b, c}) = ⊤) :
    ∃ n : ℕ, (a : A) ^ n * x ∈ B := by
  obtain ⟨n, p, hp⟩ := chart_clear h hg x
  have hz : Polynomial.aeval b p.derivative * D b = 0 := by
    rw [← chart_chain hB, ← hp, D.leibniz, hx, show D ((a : A) ^ n) = 0 from
      hB (B.pow_mem a.property n), smul_zero, smul_zero, add_zero]
  have hd : p.derivative = 0 := chart_injective hB hb
    (((mul_eq_zero.mp hz).resolve_right hb).trans (map_zero _).symm)
  refine ⟨n, ?_⟩
  rw [hp, lnd_polynomial_constant k _ hd, Polynomial.aeval_C]
  exact (p.coeff 0).property

end ZariskiCancellationCharZeroDimThree
