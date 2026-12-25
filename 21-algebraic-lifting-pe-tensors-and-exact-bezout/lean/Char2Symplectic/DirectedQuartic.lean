import Char2Symplectic.DirectedMoments

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Network
open Polynomial
variable {K : Type} [Field K]
section
variable [CharP K 2]

theorem secondDerivative (T : K[X]) : derivative (derivative T) = 0 := by
  ext n
  rw [coeff_derivative, coeff_derivative, coeff_zero]
  rcases Nat.even_or_odd n with ⟨m,hm⟩ | ⟨m,hm⟩
  · rw [hm]
    simp [CharTwo.add_self_eq_zero]
  · rw [hm, two_mul]
    simp [CharTwo.add_self_eq_zero]

/-- The Hamilton coefficient and the double-path correction on a two-site minor. -/
theorem hamiltonDerivative {H : K} (hh : H ≠ 0) (b : K) (T : K[X])
    (h : C H * T + C b * derivative T = 0) : T = 0 := by
  have hd := congrArg derivative h
  simp only [derivative_add, derivative_mul, derivative_C, secondDerivative, mul_zero,
    zero_mul, add_zero, zero_add, map_zero] at hd
  have hz := (mul_eq_zero.mp hd).resolve_left (C_ne_zero.mpr hh)
  rw [hz, mul_zero, add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (C_ne_zero.mpr hh)

/-- At one retained site the coefficient of degree four in the derivative
detects the diagonal pairing of the moving vector with its image. -/
theorem quarticDiagonal {H e : K} (hh : H ≠ 0) (he : e ≠ 0)
    (p h : K[X]) (hp : p.natDegree ≤ 4) (h₁ : h.coeff 1 = e * h.coeff 2)
    (hz : C H * derivative (p + X^4 * h) = 0) : h.coeff 2 = 0 := by
  have ha := (mul_eq_zero.mp hz).resolve_left (C_ne_zero.mpr hh)
  have hd := congrArg (fun w : K[X] => w.coeff 4) ha
  change (derivative (p + X^4*h)).coeff 4 = _ at hd
  have hfive : ((4:ℕ) : K) + 1 = 1 := by
    rw [show (4:ℕ) = 2+2 from rfl, Nat.cast_add, CharP.cast_eq_zero K 2]
    simp
  rw [coeff_derivative, coeff_add,
      coeff_eq_zero_of_natDegree_lt (p := p) (show p.natDegree < 4+1 by omega),
      show (4:ℕ) + 1 = 1 + 4 from rfl, coeff_X_pow_mul, h₁, hfive, mul_one, zero_add] at hd
  exact (mul_eq_zero.mp hd).resolve_left he

/-- In the two-site relation, the two parts have disjoint degrees. -/
theorem quarticCross {H : K} (hh : H ≠ 0) (b : K)
    (p h : K[X]) (hp : p.natDegree < 4)
    (hz : C H * (p + X^4*h) + C b * derivative (p + X^4*h) = 0) :
    p = 0 ∧ h = 0 := by
  have ha := hamiltonDerivative hh b _ hz
  have he : h = 0 := by
    ext n
    have hd := congrArg (fun w : K[X] => w.coeff (n+4)) ha
    change (p + X^4*h).coeff (n+4) = _ at hd
    rw [coeff_add, coeff_eq_zero_of_natDegree_lt (p := p)
      (show p.natDegree < n+4 by omega), coeff_X_pow_mul, zero_add] at hd
    simpa using hd
  rw [he, mul_zero, add_zero] at ha
  exact ⟨ha,he⟩

end

theorem rankOneCross {E : Type} [Field E] (τ : E ≃+* E)
    {d : E} (hd : d ≠ 0) (u a w : E) (ha : a = 0)
    (h : w * a + d * (u * τ u) = 0) : u = 0 := by
  rw [ha, mul_zero, zero_add] at h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd)).elim id (map_eq_zero τ).mp

section
variable {V : Type} [AddCommGroup V] [Module K V]
variable (J : LinearMap.BilinForm K V)

def conformal (L : Module.End K V) (e : K) :=
  ∀ x y, J x (L y) = J (L x) y + e * J x y

theorem mixedPair (hs : ∀ x y, J x y = J y x) {A B : Module.End K V} {e f : K}
    (ha : conformal J A e) (hb : conformal J B f) (v : V)
    (h₁ : J v (A v) = 0) (h₂ : J v (B v) = 0) :
    J v (A (B v)) = J v (B (A v)) ∧ J v (A (B v)) = J (A v) (B v) := by
  rw [ha v (B v), hb v (A v), h₁, h₂, mul_zero, mul_zero, add_zero, add_zero, hs (B v)]
  exact ⟨rfl,rfl⟩

theorem cubicPair [CharP K 2] (hs : ∀ x y, J x y = J y x) (halt : ∀ x, J x x = 0)
    {A B : Module.End K V} {e f : K} (ha : conformal J A e) (hb : conformal J B f)
    (v : V) (h₁ : J v (A v) = 0) (h₂ : J v (B v) = 0) (h₃ : J (A v) (B v) = 0) :
    J v (A (A (B v))) + J v (A (B (A v))) + J v (B (A (A v))) = J (A v) (B (A v)) := by
  have hx := mixedPair J hs ha hb v h₁ h₂
  have hy := hx.2.trans h₃
  have hz := hx.1.symm.trans hy
  have hw : J v (A (A v)) = 0 := by rw [ha, halt, h₁, mul_zero, add_zero]
  rw [ha v (A (B v)), ha (A v) (B v), ha v (B (A v)), hb v (A (A v)), hs (B v),
    hy, hz, hw, h₃]
  simp only [mul_zero, add_zero, add_right_comm _ (J (A v) (B (A v))),
    CharTwo.add_self_eq_zero, zero_add]
end

end Char2Symplectic.Network
