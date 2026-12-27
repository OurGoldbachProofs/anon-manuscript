import HassePolynomialMethod.FactorialGrid
import Mathlib.Data.Nat.Choose.Lucas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace HassePolynomialMethod
open Polynomial Finset

theorem minimum_monic_test {N d : ℕ} [NeZero N] (h : N ∣ d.factorial)
    (hl : ∀ j < d, ¬ N ∣ j.factorial) :
    (∀ x : ZMod N, (falling (ZMod N) d).eval x = 0) ∧
    ∀ j < d, ∃ x : ZMod N, (falling (ZMod N) j).eval x ≠ 0 := by
  have e (i : ℕ) : (∀ x : ZMod N, (falling (ZMod N) i).eval x = 0) ↔ N ∣ i.factorial := by
    simpa using factorial_obstruction (N := N) 1 i
  refine ⟨(e d).mpr h,fun j hj => ?_⟩
  exact not_forall.mp (mt (e j).mp (hl j hj))

/-- The first scaled and first monic falling products, with witnesses below both. -/
def Boundary (N a p d : ℕ) [NeZero N] : Prop :=
  (a : ZMod N) ≠ 0 ∧ (a : ZMod N)^2 = 0 ∧
  (∀ x : ZMod N, (a : ZMod N) * (falling (ZMod N) p).eval x = 0) ∧
  (∀ j < p, ∃ x : ZMod N, (a : ZMod N) * (falling (ZMod N) j).eval x ≠ 0) ∧
  (∀ x : ZMod N, (falling (ZMod N) d).eval x = 0) ∧
  ∀ j < d, ∃ x : ZMod N, (falling (ZMod N) j).eval x ≠ 0

theorem local_boundary {N a p d : ℕ} [NeZero N] (ha : ¬N ∣ a) (hz : N ∣ a^2)
    (hp : N ∣ a*p.factorial) (hl : ∀ j : Fin p, ¬N ∣ a*j.val.factorial)
    (hd : N ∣ d.factorial) (hb : ∀ j : Fin d, ¬N ∣ j.val.factorial) : Boundary N a p d := by
  refine ⟨mt (ZMod.natCast_eq_zero_iff _ _).mp ha,?_,(factorial_obstruction _ _).mpr hp,
    fun j hj => ?_,minimum_monic_test hd (fun j hj => hb ⟨j,hj⟩)⟩
  · rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
    exact hz
  · exact not_forall.mp (mt (factorial_obstruction _ _).mp (hl ⟨j,hj⟩))

theorem small_boundaries : Boundary 4 2 2 4 ∧ Boundary 8 4 2 4 ∧
    Boundary 9 3 3 6 ∧ Boundary 25 5 5 10 := by
  refine ⟨?_,?_,?_,?_⟩ <;> apply local_boundary <;> decide

theorem lucas_jet {p d j k : ℕ} [Fact p.Prime] (hd : d < p^k) (hj : j < p^k) :
    (hasseDeriv j (X ^ d : (ZMod p)[X])).eval 1 =
      ∏ i ∈ range k, (((d / p^i % p).choose (j / p^i % p)) : ZMod p) := by
  rw [← monomial_one_right_eq_X_pow,hasseDeriv_monomial,← C_mul_X_pow_eq_monomial]
  simp only [eval_mul,eval_C,eval_X_pow,one_pow,mul_one,← Nat.cast_prod]
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr (Choose.lucas_theorem_nat hd hj)

theorem lucas_gap {p d j k : ℕ} [Fact p.Prime] (hd : d < p^k) (hj : j < p^k)
    (i : ℕ) (hi : i < k) (h : d / p^i % p < j / p^i % p) :
    (hasseDeriv j (X ^ d : (ZMod p)[X])).eval 1 = 0 := by
  rw [lucas_jet hd hj]
  exact prod_eq_zero (mem_range.mpr hi) (by rw [Nat.choose_eq_zero_of_lt h,Nat.cast_zero])
end HassePolynomialMethod
