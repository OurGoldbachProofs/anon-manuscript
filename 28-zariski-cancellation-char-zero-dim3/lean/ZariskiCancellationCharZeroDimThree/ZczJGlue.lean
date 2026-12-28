import ZariskiCancellationCharZeroDimThree.ZczJSlopes

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Asanuma

variable {k : Type} [Field k]

theorem glue_monomial {B : Type} [CommRing B] (q : Polynomial B) (b : B) (i : ℕ) :
    Polynomial.eval (Polynomial.C b) (q.map Polynomial.C * Polynomial.C (Polynomial.X ^ i)) =
      Polynomial.C (q.eval b) * Polynomial.X ^ i := by
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map, Polynomial.eval₂_at_apply]

/-- A common degree bound lets a polynomial-valued family be glued from
the extensions of its individual coefficients. -/
theorem glue_coeffs (F : kˣ → Polynomial (A k)) (d : ℕ)
    (hd : ∀ u i, d < i → (F u).coeff i = 0)
    (h : ∀ i : ℕ, i ≤ d → Danielewski.Extends fun u : kˣ => (F u).coeff i) :
    Danielewski.Extends F := by
  have hs : ∀ i : ℕ, ∃ q : Polynomial (A k), ∀ u : kˣ,
      q.eval (Danielewski.scalar (A k) u) = (F u).coeff i := by
    intro i
    rcases le_or_gt i d with hi | hi
    · exact h i hi
    · exact ⟨0, fun u => by rw [Polynomial.eval_zero, hd u i hi]⟩
  choose Q hQ using hs
  refine ⟨∑ i ∈ Finset.range (d + 1),
    (Q i).map Polynomial.C * Polynomial.C (Polynomial.X ^ i), ?_⟩
  intro u
  have hu : (F u).natDegree ≤ d := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (hd u)
  rw [Polynomial.eval_finsetSum]
  refine Eq.trans ?_ ((F u).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hu)).symm
  apply Finset.sum_congr rfl
  intro i _
  rw [← hQ]
  exact glue_monomial (Q i) (Danielewski.scalar (A k) u) i

/-- Extraction of an inner coefficient from a polynomial in two
variables, valid for every specialization of the outer parameter. -/
theorem take_coeff_all {B : Type} [CommRing B] (p : Polynomial (Polynomial B)) (i : ℕ) :
    ∃ q : Polynomial B, ∀ b : B, q.eval b = (p.eval (Polynomial.C b)).coeff i := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    obtain ⟨s, hs⟩ := hp
    obtain ⟨t, ht⟩ := hr
    exact ⟨s + t, fun b => by rw [Polynomial.eval_add, hs, ht, Polynomial.eval_add,
      Polynomial.coeff_add]⟩
  | monomial n a =>
    exact ⟨Polynomial.monomial n (a.coeff i), fun b => by
      rw [Polynomial.eval_monomial, Polynomial.eval_monomial, ← map_pow,
        Polynomial.coeff_mul_C]⟩

theorem take_coeff (p : Polynomial (Polynomial (A k))) (i : ℕ) :
    ∃ q : Polynomial (A k), (∀ u : kˣ, q.eval (Danielewski.scalar (A k) u) =
      (p.eval (Danielewski.scalar (Polynomial (A k)) u)).coeff i) ∧
      q.eval 0 = (p.eval 0).coeff i := by
  obtain ⟨q, hq⟩ := take_coeff_all p i
  refine ⟨q, fun u => ?_, by rw [hq, map_zero]⟩
  rw [hq, show Danielewski.scalar (Polynomial (A k)) u =
      Polynomial.C (Danielewski.scalar (A k) u) from Polynomial.algebraMap_apply _]

theorem divides_poly {B : Type} [CommRing B] {b : B} {p : Polynomial B}
    (h : ∀ i, b ∣ p.coeff i) : Polynomial.C b ∣ p :=
  (Polynomial.C_dvd_iff_dvd_coeff b p).mpr h

end ZariskiCancellationCharZeroDimThree.Asanuma
