import K3HassePrincipleAndAllOrderFibrations.KhfEisenCharacterThreeSum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace K3HassePrincipleAndAllOrderFibrations
namespace Eisen

/-! The supplementary cubic law at three. On each free orbit of the cyclic rotation
the additive error of the Eisenstein imaginary coordinate is divisible by nine.
Only the point with all coordinates equal to one third contributes. -/

variable {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) E}

lemma logPair (h3 : χ ^ 3 = 1) {x y : ZMod p} (hx : x ≠ 0) (hy : y ≠ 0) :
    (χ (x * y)).im ≡ (χ x).im + (χ y).im [ZMOD 3] := by
  obtain ⟨i, hi, he⟩ := MulChar.exists_apply_eq_pow h3 primitive hx
  obtain ⟨j, hj, hf⟩ := MulChar.exists_apply_eq_pow h3 primitive hy
  rw [map_mul, he, hf]
  interval_cases i <;> interval_cases j <;> decide

lemma correctionDivisible (h3 : χ ^ 3 = 1) (x y z : ZMod p) :
    3 ∣ correction χ x y z := by
  by_cases hx : x = 0
  · simp [correction, coordinate, hx, χ.map_zero]
  by_cases hy : y = 0
  · simp [correction, coordinate, hy, χ.map_zero]
  by_cases hz : z = 0
  · simp [correction, coordinate, hz, χ.map_zero]
  have h₁ := (logPair h3 hx hy).eq
  have h₂ := (logPair h3 (mul_ne_zero hx hy) hz).eq
  simp only [correction, coordinate, hx, hy, hz, or_self, ↓reduceIte]
  omega

lemma correctionCyclic (χ : MulChar (ZMod p) E) (x y z : ZMod p) :
    correction χ y z x = correction χ x y z := by
  rw [correction, correction, show y * z * x = x * y * z by ring]
  ring

lemma correctionFixed (h3 : χ ^ 3 = 1) (hp : (3 : ZMod p) ≠ 0) :
    correction χ 3⁻¹ 3⁻¹ (1 - 3⁻¹ - 3⁻¹) = 3 * (χ 3).im := by
  have h₁ : (1 : ZMod p) - 3⁻¹ - 3⁻¹ = 3⁻¹ := by field_simp; ring
  have hn := inv_ne_zero hp
  have h₂ : χ ((3 : ZMod p)⁻¹ * 3⁻¹ * 3⁻¹) = 1 := by
    rw [← pow_two, ← pow_succ, map_pow, ← MulChar.pow_apply' χ (by decide : 3 ≠ 0),
      h3, MulChar.one_apply hn.isUnit]
  have h₃ : χ 3⁻¹ = star (χ 3) := by rw [starCubic h3, MulChar.inv_apply']
  rw [h₁, correction, h₂]
  simp only [coordinate, hn, or_self, ↓reduceIte, h₃, QuadraticAlgebra.im_star]
  change 0 - _ - _ - _ = _
  ring

lemma tripleCongruence (h : χ ≠ 1) (h3 : χ ^ 3 = 1) (hp : (3 : ZMod p) ≠ 0) :
    (jacobiSum χ χ).im ≡ -3 * (χ 3).im [ZMOD 9] := by
  let f (a : ZMod p × ZMod p) := correction χ a.1 a.2 (1 - a.1 - a.2)
  have hf (a : ZMod p × ZMod p) : f (rotateTriple p a) = f a := by
    rcases a with ⟨x,y⟩
    change correction χ y (1 - x - y) (1 - y - (1 - x - y)) = correction χ x y (1 - x - y)
    rw [show 1 - y - (1 - x - y) = x by ring]
    exact correctionCyclic χ x y _
  have he := threeOrbit (rotateTriple p) _ f rotateCube (rotateFixed hp) hf
    (fun a => correctionDivisible h3 _ _ _)
  simp only [f, sumCorrection h h3, correctionFixed h3 hp] at he
  simpa only [neg_neg, neg_mul] using he.neg

/-- The imaginary part of the Jacobi sum determines the cubic character of three. -/
theorem supplement (h : χ ≠ 1) (h3 : χ ^ 3 = 1) (hp : p % 3 = 1) :
    ∃ k : ℕ, k < 3 ∧ χ 3 = w ^ k ∧ (jacobiSum χ χ).im ≡ -3 * (k : ℤ) [ZMOD 9] := by
  have hp3 : p ≠ 3 := by omega
  have hn : (3 : ZMod p) ≠ 0 := by
    exact_mod_cast (CharP.cast_ne_zero_of_ne_of_prime (ZMod p) Nat.prime_three hp3)
  obtain ⟨k, hk, he⟩ := MulChar.exists_apply_eq_pow h3 primitive hn
  refine ⟨k, hk, he, (tripleCongruence h h3 hn).trans ?_⟩
  rw [he]
  interval_cases k <;> decide

end Eisen
end K3HassePrincipleAndAllOrderFibrations
