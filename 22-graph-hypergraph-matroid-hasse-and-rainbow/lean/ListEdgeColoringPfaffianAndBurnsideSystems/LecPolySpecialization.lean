import Mathlib.Algebra.MvPolynomial.Monad
import ListEdgeColoringPfaffianAndBurnsideSystems.LecPolyCone

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Poly

variable {V R : Type} [DecidableEq V] [CommSemiring R]

/-- Use one common color on a set of variables. -/
noncomputable def shade (t : Finset V) (i : V) : MvPolynomial V R :=
  if i ∈ t then 1 else MvPolynomial.X i

noncomputable def freeze (t : Finset V) (P : MvPolynomial V R) : MvPolynomial V R :=
  MvPolynomial.bind₁ (shade t) P

theorem freeze_monomial (t : Finset V) (e : V →₀ ℕ) (r : R) :
    freeze t (MvPolynomial.monomial e r) =
    MvPolynomial.monomial (e.filter (fun i => i ∉ t)) r := by
  rw [freeze, MvPolynomial.bind₁_monomial, MvPolynomial.monomial_eq,
    Finsupp.prod, Finsupp.support_filter, Finset.prod_filter]
  congr 1
  refine Finset.prod_congr rfl (fun i _ => ?_)
  by_cases hi : i ∈ t <;> simp [shade, hi]

theorem filter_eq_iff_fits {t : Finset V} {d : V →₀ ℕ}
    (hz : ∀ i ∈ t, d i = 0) (e : V →₀ ℕ) :
    e.filter (fun i => i ∉ t) = d ↔ Fits t d e := by
  constructor
  · intro h i
    by_cases hi : i ∈ t
    · exact ⟨by rw [hz i hi]; exact Nat.zero_le _, fun hn => (hn hi).elim⟩
    have he : e i = d i := by
      simpa [Finsupp.filter_apply, hi] using DFunLike.congr_fun h i
    exact ⟨he.ge, fun _ => he⟩
  intro h
  ext i
  by_cases hi : i ∈ t
  · simp [hi, hz i hi]
  simp [hi, (h i).2 hi]

/-- At the last threshold, the sum has become a single coefficient of the
specialized polynomial. -/
theorem freeze_coeff (P : MvPolynomial V R) {t : Finset V} {d : V →₀ ℕ}
    (hz : ∀ i ∈ t, d i = 0) :
    (freeze t P).coeff d = mass P t d := by
  classical
  unfold mass
  conv_lhs => rw [MvPolynomial.as_sum P]
  rw [freeze, map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  change (freeze t (MvPolynomial.monomial e (P.coeff e))).coeff d = _
  rw [freeze_monomial, MvPolynomial.coeff_monomial]
  simp only [filter_eq_iff_fits hz]

theorem freeze_nonzero {P : MvPolynomial V R} {t : Finset V} {d : V →₀ ℕ}
    (hz : ∀ i ∈ t, d i = 0) (h : mass P t d ≠ 0) : freeze t P ≠ 0 := by
  intro he
  rw [← freeze_coeff P hz, he] at h
  exact h (by simp)

theorem freeze_empty (P : MvPolynomial V R) : freeze ∅ P = P := by
  have h : shade (R := R) (∅ : Finset V) = MvPolynomial.X := by
    funext i
    simp [shade]
  rw [freeze, h, MvPolynomial.bind₁_X_left]
  rfl

end Lec.Poly
