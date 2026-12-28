import ZariskiCancellationCharZeroDimThree.ZczEDifferential
import ZariskiCancellationCharZeroDimThree.ZczLIntegral

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree

universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
  {D : Derivation k A A}

/-- The finite Taylor data of one element along a derivation. -/
def OrbitJets (D : Derivation k A A) (a : A) (p : Polynomial A) : Prop :=
  ∀ n : ℕ, Polynomial.eval 0 (Polynomial.derivative^[n] p) = D^[n] a

theorem orbitJets_at_zero {a : A} {p : Polynomial A} (h : OrbitJets D a p) :
    p.eval 0 = a := h 0

theorem orbitJets_diff {a : A} {p : Polynomial A} (h : OrbitJets D a p) :
    OrbitJets D (D a) p.derivative := by
  intro n
  rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply]
  exact h (n+1)

theorem orbitJets_const {a : A} (h : D a = 0) : OrbitJets D a (Polynomial.C a) := by
  intro n
  cases n with
  | zero => exact Polynomial.eval_C
  | succ n =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply D, Polynomial.derivative_C,
      Polynomial.iterate_derivative_zero, Polynomial.eval_zero, h, lnd_iterate_zero]

theorem orbitJets_coeff {a : A} {p : Polynomial A} (h : OrbitJets D a p) (n : ℕ) :
    (n.factorial : A) * p.coeff n = D^[n] a := by
  have e := h n
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative] at e
  simpa [nsmul_eq_mul, Nat.descFactorial_eq_factorial_mul_choose] using e

variable [CharZero k]

theorem orbitJets_unique {a : A} {p q : Polynomial A} (hp : OrbitJets D a p)
    (hq : OrbitJets D a q) : p = q := by
  ext n
  exact (lnd_nat_unit k A n.factorial (Nat.factorial_ne_zero n)).mul_left_cancel
    ((orbitJets_coeff hp n).trans (orbitJets_coeff hq n).symm)

theorem orbitJets_exists (hD : IsLND D) (a : A) : ∃ p, OrbitJets D a p := by
  obtain ⟨n, hn⟩ := hD a
  induction n generalizing a with
  | zero =>
    change a = 0 at hn
    subst a
    exact ⟨_, orbitJets_const (map_zero D)⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hn
    obtain ⟨q, hq⟩ := ih (D a) hn
    obtain ⟨p, hp⟩ := lnd_polynomial_primitive k A q
    refine ⟨p + Polynomial.C (a - p.eval 0), fun i => ?_⟩
    cases i with
    | zero =>
      rw [Function.iterate_zero_apply, Function.iterate_zero_apply, Polynomial.eval_add,
        Polynomial.eval_C, add_sub_cancel]
    | succ i =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply D,
        Polynomial.derivative_add, Polynomial.derivative_C, add_zero, hp]
      exact hq i

end ZariskiCancellationCharZeroDimThree
