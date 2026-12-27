import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreConjectureIITrialityAndExceptional

structure SymCompAlgebra (K V : Type) [Field K] [AddCommGroup V] [Module K V] where
  mul : V → V → V
  n : V → K
  b : V → V → K
  addL : ∀ x y z, mul (x + y) z = mul x z + mul y z
  addR : ∀ x y z, mul x (y + z) = mul x y + mul x z
  smulL : ∀ (c : K) x y, mul (c • x) y = c • mul x y
  smulR : ∀ (c : K) x y, mul x (c • y) = c • mul x y
  polar : ∀ x y, n (x + y) = n x + n y + b x y
  quad : ∀ (c : K) x, n (c • x) = c ^ 2 * n x
  scale : ∀ (c : K) x y, b (c • x) y = c * b x y
  linear : ∀ x y z, b (x + y) z = b x z + b y z
  regular : ∀ x, (∀ y, b x y = 0) → x = 0
  assoc : ∀ x y z, b (mul x y) z = b x (mul y z)
  left : ∀ x y, mul (mul x y) x = n x • y
  right : ∀ x y, mul x (mul y x) = n x • y
  comp : ∀ x y, n (mul x y) = n x * n y

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem composition_of_flex (m : V → V → V) (n : V → K) (b : V → V → K)
    (two : (2 : K) ≠ 0) (diag : ∀ x, b x x = 2 * n x)
    (scale : ∀ (c : K) x y, b (c • x) y = c * b x y)
    (cyc : ∀ x y z, b (m x y) z = b (m z x) y)
    (flex : ∀ x y, m (m x y) x = n x • y)
    (x y : V) : n (m x y) = n x * n y := by
  apply mul_left_cancel₀ two
  rw [← diag, cyc, flex, scale, diag]
  ring

end SerreConjectureIITrialityAndExceptional
