import ZariskiCancellationCharZeroDimThree.ZczREquation
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R]

/-- Polynomial substitution preserves congruences, including over
nonreduced algebras. -/
theorem res_dvd_sub_eval {σ : Type} (q : R) {v w : σ → R}
    (h : ∀ i, q ∣ v i - w i) (P : MvPolynomial σ k) :
    q ∣ MvPolynomial.aeval v P - MvPolynomial.aeval w P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, sub_self]; exact dvd_zero _
  | add p r hp hr =>
    rw [map_add, map_add, add_sub_add_comm]
    exact dvd_add hp hr
  | mul_X p i hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    have he := dvd_add (hp.mul_right (v i)) ((h i).mul_left (MvPolynomial.aeval w p))
    rw [show MvPolynomial.aeval v p * v i - MvPolynomial.aeval w p * w i =
      (MvPolynomial.aeval v p - MvPolynomial.aeval w p) * v i +
      MvPolynomial.aeval w p * (v i - w i) by ring]
    exact he

/-- Normal form z + d(x)g(x,z,t). -/
noncomputable def resNormal (d : Polynomial k) (G : MvPolynomial (Fin 3) k) :
    MvPolynomial (Fin 3) k :=
  MvPolynomial.X 1 + Polynomial.aeval (MvPolynomial.X 0) d * G

/-- The right hand side after reducing the exponent by one.
The subtraction of G(x,0,t) makes the reduction modulo d exactly z. -/
noncomputable def resNext (d : Polynomial k) (G : MvPolynomial (Fin 3) k) :
    MvPolynomial (Fin 3) k :=
  let X : Fin 3 → MvPolynomial (Fin 3) k := MvPolynomial.X
  let u := X 1 - MvPolynomial.aeval ![X 0,0,X 2] G
  u + MvPolynomial.aeval ![X 0,Polynomial.aeval (X 0) d * u,X 2] G

theorem res_next_congruent (d : Polynomial k) (G : MvPolynomial (Fin 3) k) :
    Polynomial.aeval (MvPolynomial.X 0) d ∣ resNext d G - MvPolynomial.X 1 := by
  unfold resNext
  dsimp only
  rw [sub_add_eq_add_sub, sub_right_comm, add_sub_cancel_left]
  apply res_dvd_sub_eval
  intro i
  fin_cases i
  · change _ ∣ MvPolynomial.X 0 - MvPolynomial.X 0
    rw [sub_self]; exact dvd_zero _
  · change _ ∣ _ * _ - 0
    rw [sub_zero]
    exact dvd_mul_right _ _
  · change _ ∣ MvPolynomial.X 2 - MvPolynomial.X 2
    rw [sub_self]; exact dvd_zero _

theorem res_exists_normal {d : Polynomial k} {P : MvPolynomial (Fin 3) k}
    (h : Polynomial.aeval (MvPolynomial.X 0) d ∣ P - MvPolynomial.X 1) :
    ∃ G, P = resNormal d G := by
  obtain ⟨G, hG⟩ := h
  exact ⟨G, by rw [resNormal, ← hG, add_sub_cancel]⟩

end ZariskiCancellationCharZeroDimThree
