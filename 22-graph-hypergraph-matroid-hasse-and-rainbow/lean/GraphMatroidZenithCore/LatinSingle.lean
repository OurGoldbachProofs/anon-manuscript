import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Field.ZMod
import GraphMatroidZenithCore.LatinMatch
import GraphMatroidZenithCore.TopForm

/-! The signed matching coefficient of a regular board modulo the prime squared.
A direct proof using polynomial differentiation and the top form. -/

namespace GraphMatroidZenith

open MvPolynomial Finset Matrix GraphMatroidUltimate

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} {d : ι × ι →₀ ℕ}

theorem latinPower_cast (R : Type*) [CommRing R] (k : ℕ) (D : ι × ι →₀ ℕ) :
    (latinPower ℤ k D : R) = latinPower R k D := by
  let f := Int.castRingHom R
  have hx : (MvPolynomial.map f).mapMatrix (latinX ι ℤ) = latinX ι R := by
    ext i j : 1
    exact MvPolynomial.map_X _ _
  change f _ = _
  unfold latinPower
  rw [← coeff_map, map_pow, RingHom.map_det, hx]

theorem latinTop [Fact p.Prime] (hd : LatinRegular (p - 1) d) :
    (p : ℤ) ∣ latinPower ℤ (p - 1) d - ((p-1).factorial : ℤ) ^ Fintype.card ι := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, latinPower_cast,
    Int.cast_pow, Int.cast_natCast, sub_eq_zero]
  unfold latinPower
  rw [topForm (p := p)]
  exact latinRegularRows _ _ hd.simple hd.row hd.col

omit [DecidableEq ι] in
theorem latinEdge (hd : LatinRegular p d) (hp : 0 < p) (a : ι) :
    ∃ b, d (a,b) = 1 := by
  by_contra! h
  have ha : ∑ j, d (a,j) = 0 :=
    sum_eq_zero fun j _ => by have := hd.simple (a,j); specialize h j; omega
  rw [hd.row] at ha
  omega

theorem latinPointed (hd : LatinRegular p d) [Fact p.Prime] (a b : ι)
    (he : d (a,b) = 1) :
    (p : ℤ) ^ 2 ∣ latinPower ℤ p d - (p : ℤ) *
      ((p-1).factorial : ℤ) ^ Fintype.card ι * (latinMatrix ℤ d).adjugate b a := by
  rw [latinDerivative _ _ _ _ he, Matrix.adjugate_apply, Matrix.det_apply',
    mul_assoc (p : ℤ) _ (∑ _, _), ← mul_sub, sq]
  apply mul_dvd_mul_left
  rw [Finset.mul_sum, ← sum_sub_distrib]
  apply dvd_sum
  intro σ _
  rw [latinPerm_test hd.simple a b he]
  by_cases h : latinPerm σ ≤ d
  · rw [ite_eq_left h, ite_eq_left h, ← sub_mul]
    exact dvd_mul_of_dvd_left (latinTop (latinPerm_sub hd h)) _
  · simp [h]

theorem latinMinor_all (hd : LatinRegular p d) (a b : ι) :
    (p : ℤ) ^ 2 ∣ (latinMatrix ℤ d).det - (p : ℤ) * (Fintype.card ι : ℤ) *
      (latinMatrix ℤ d).adjugate b a := by
  let E := latinMatrix ℤ d
  have hr (i : ι) : ∑ j, E i j = (p : ℤ) := by
    simp only [E, latinMatrix, of_apply, ← Nat.cast_sum, hd.row]
  have hc (j : ι) : ∑ i, E i j = (p : ℤ) := by
    simp only [E, latinMatrix, of_apply, ← Nat.cast_sum, hd.col]
  let f := Int.castRingHom (ZMod p)
  have hrow (i : ι) : ∑ j, f.mapMatrix E i j = 0 := by
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, ← map_sum, hr, map_natCast,
      ZMod.natCast_self]
  have he : (p : ℤ) ∣ E.adjugate a a - E.adjugate b a := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change f _ = _
    rw [map_sub, sub_eq_zero]
    have hj := latinCofactor_eq _ hrow a a b
    rw [← f.map_adjugate] at hj
    exact hj
  have hh := mul_dvd_mul_left (p : ℤ) (dvd_mul_of_dvd_right he (Fintype.card ι : ℤ))
  rw [← sq] at hh
  convert dvd_add (latinMinor_mod p E a hr hc) hh using 1
  unfold E
  ring

variable [Nonempty ι] [Fact p.Prime]

theorem latinFirst (hd : LatinRegular p d) : (p : ℤ) ∣ latinPower ℤ p d := by
  obtain ⟨a⟩ := ‹Nonempty ι›
  obtain ⟨b,hb⟩ := latinEdge hd (Fact.out : p.Prime).pos a
  rw [latinDerivative p d a b hb]
  exact dvd_mul_right _ _

/-- Cleared-denominator replacement for one complete block of p matchings. -/
theorem latinSingle (hd : LatinRegular p d) :
    (p : ℤ) ^ 2 ∣ (Fintype.card ι : ℤ) * latinPower ℤ p d -
      ((p-1).factorial : ℤ) ^ Fintype.card ι * (latinMatrix ℤ d).det := by
  obtain ⟨a⟩ := ‹Nonempty ι›
  obtain ⟨b,hb⟩ := latinEdge hd (Fact.out : p.Prime).pos a
  have h₁ := dvd_mul_of_dvd_right (latinPointed hd a b hb) (Fintype.card ι : ℤ)
  have h₂ := dvd_mul_of_dvd_right (latinMinor_all hd a b)
    (((p-1).factorial : ℤ) ^ Fintype.card ι)
  convert dvd_sub h₁ h₂ using 1
  ring

end GraphMatroidZenith
