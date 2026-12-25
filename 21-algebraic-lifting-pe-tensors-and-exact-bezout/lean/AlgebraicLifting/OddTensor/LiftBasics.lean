import Mathlib

/-! # Determinant lifts over prime fields

A background is constant with respect to the formal variable. The condition
on the derivative is equivalent to descent along the substitution X ↦ X^p.
No bound on the degrees of the entries is used.
-/

noncomputable section

namespace AlgebraicLifting.OddTensor.Lift

open Polynomial Matrix

variable {p n : ℕ} [Fact p.Prime]

abbrev Square (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R

def Stationary (L : Square n (ZMod p)[X]) : Prop :=
  ∀ i j, derivative (L i j) = 0

def Universal (P : Square n (ZMod p) → Prop) (L : Square n (ZMod p)[X]) : Prop :=
  ∀ A, P A → derivative (A.map C + L).det = 0

def Alternating (A : Square n (ZMod p)) : Prop :=
  ∀ i j, A j i = -A i j

def Interpolates (L : Square n (ZMod p)[X]) (B : Square n (ZMod p)) : Prop :=
  ∀ i j, (X ^ p - X) ∣ L i j - X * C (B i j)

theorem two_ne (hp : 3 ≤ p) : (2 : (ZMod p)[X]) ≠ 0 := by
  simpa using CharP.cast_ne_zero_of_ne_of_prime ((ZMod p)[X]) (p := p)
    Nat.prime_two (by omega)

theorem derivative_iff_expand (f : (ZMod p)[X]) :
    derivative f = 0 ↔ ∃ g, f = expand (ZMod p) p g := by
  constructor
  · exact fun h => ⟨contract p f, (expand_contract' p h).symm⟩
  · rintro ⟨g, rfl⟩
    rw [derivative_expand, CharP.cast_eq_zero _ p, zero_mul, mul_zero]

theorem universal_iff_expand (P : Square n (ZMod p) → Prop) (L : Square n (ZMod p)[X]) :
    Universal P L ↔ ∀ A, P A → ∃ g, (A.map C + L).det = expand (ZMod p) p g :=
  forall_congr' fun _ => imp_congr_right fun _ => derivative_iff_expand _

theorem stationary_universal {L : Square n (ZMod p)[X]} (h : Stationary L)
    (P : Square n (ZMod p) → Prop) : Universal P L := by
  intro A _
  apply (derivative_iff_expand _).mpr
  refine ⟨((A.map C + L).map (contract p)).det, ?_⟩
  rw [AlgHom.map_det]
  congr 1
  ext i j : 1
  exact (expand_contract' p (by simp [h i j])).symm

theorem vanishing_iff_dvd (f : (ZMod p)[X]) :
    (∀ a, eval a f = 0) ↔ X ^ p - X ∣ f := by
  constructor
  · intro h
    by_cases hf : f = 0
    · exact hf.symm ▸ dvd_zero _
    have mon : (X ^ p - X : (ZMod p)[X]).Monic :=
      (monic_X_pow _).sub_of_left (by
        rw [degree_X_pow, degree_X]
        exact_mod_cast (Fact.out : p.Prime).one_lt)
    have hs : (X ^ p - X : (ZMod p)[X]).Splits := by
      rw [splits_iff_card_roots, natDegree_X_pow_sub_X (Fact.out : p.Prime).one_lt]
      simpa using congrArg Multiset.card (show (X ^ p - X : (ZMod p)[X]).roots = Finset.univ.val by
        simpa [ZMod.card] using FiniteField.roots_X_pow_card_sub_X (ZMod p))
    have hr : (X ^ p - X : (ZMod p)[X]).roots = Finset.univ.val := by
      simpa [ZMod.card] using FiniteField.roots_X_pow_card_sub_X (ZMod p)
    rw [hs.eq_prod_roots_of_monic mon, hr, Multiset.prod_X_sub_C_dvd_iff_le_roots hf,
      Multiset.le_iff_subset Finset.univ.nodup]
    exact fun a _ => (mem_roots hf).mpr (h a)
  · rintro ⟨g, rfl⟩ a
    simp [ZMod.pow_card]

/-- A normal form for all prime-field lifts with entrywise vanishing derivative. -/
theorem stationary_iff_normal {L : Square n (ZMod p)[X]} {B : Square n (ZMod p)}
    (h : Interpolates L B) :
    Stationary L ↔ ∃ R : Square n (ZMod p)[X],
      L = (X ^ p : (ZMod p)[X]) • B.map C +
        (X ^ (p ^ 2) - X ^ p : (ZMod p)[X]) • R.map (expand (ZMod p) p) := by
  constructor
  · intro hL
    have aux (i j : Fin n) :
        X ^ p - X ∣ contract p (L i j) - X * C (B i j) := by
      apply (vanishing_iff_dvd _).mp
      intro a
      have ha := (vanishing_iff_dvd _).mpr (h i j) a
      have he := expand_eval p (contract p (L i j)) a
      rw [expand_contract' p (hL i j), ZMod.pow_card] at he
      simpa only [eval_sub, he] using ha
    choose R hR using aux
    refine ⟨Matrix.of R, ?_⟩
    ext i j : 1
    have e := congrArg (expand (ZMod p) p) (hR i j)
    rw [map_sub, map_mul, map_mul, map_sub, map_pow, expand_X, expand_C,
      expand_contract' p (hL i j), ← pow_mul, ← pow_two] at e
    exact sub_eq_iff_eq_add'.mp e
  · rintro ⟨R, rfl⟩ i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, pow_two,
      pow_mul, derivative_add, derivative_mul, derivative_sub, derivative_C, derivative_expand,
      derivative_pow, CharP.cast_eq_zero _ p, map_zero, zero_mul, mul_zero, add_zero, sub_zero]

/-- The coefficient of one perturbed entry is the signed complementary minor. -/
theorem det_add_entry {R : Type} [CommRing R] (A : Square (n+1) R)
    (i j : Fin (n+1)) (x : R) :
    (A + single i j x).det = A.det + (-1) ^ (i.val + j.val) * x *
      (A.submatrix i.succAbove j.succAbove).det := by
  rw [det_succ_row _ i, det_succ_row A i]
  have he (k : Fin (n+1)) :
      (A + single i j x).submatrix i.succAbove k.succAbove =
        A.submatrix i.succAbove k.succAbove := by
    ext a b
    simp [(Fin.succAbove_ne i a).symm]
  simp only [he, Matrix.add_apply, Matrix.single_apply, eq_self, true_and, mul_add, add_mul, Finset.sum_add_distrib,
    mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

end AlgebraicLifting.OddTensor.Lift
