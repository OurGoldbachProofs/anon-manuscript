import SerreConjectureIITrialityAndExceptional.SctComposition

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 2400000

namespace SerreConjectureIITrialityAndExceptional.Oct

variable {K : Type} [Field K]
variable (a b c : K)

abbrev O (K : Type) := Fin 8 → K

def bar (x : O K) : O K := ![x 0,
    -x 1,
    -x 2,
    -x 3,
    -x 4,
    -x 5,
    -x 6,
    -x 7]

def product (x y : O K) : O K :=
  ![x 0 * y 0 + a * x 1 * y 1 + b * x 2 * y 2 - a * b * x 3 * y 3 + c * x 4 * y 4 - a * c * x 5 * y 5 - b * c * x 6 * y 6 + a * b * c * x 7 * y 7,
    x 0 * y 1 + x 1 * y 0 - b * x 2 * y 3 + b * x 3 * y 2 - c * x 4 * y 5 + c * x 5 * y 4 - b * c * x 6 * y 7 + b * c * x 7 * y 6,
    x 0 * y 2 + a * x 1 * y 3 + x 2 * y 0 - a * x 3 * y 1 - c * x 4 * y 6 + a * c * x 5 * y 7 + c * x 6 * y 4 - a * c * x 7 * y 5,
    x 0 * y 3 + x 1 * y 2 - x 2 * y 1 + x 3 * y 0 - c * x 4 * y 7 + c * x 5 * y 6 - c * x 6 * y 5 + c * x 7 * y 4,
    x 0 * y 4 + a * x 1 * y 5 + b * x 2 * y 6 - a * b * x 3 * y 7 + x 4 * y 0 - a * x 5 * y 1 - b * x 6 * y 2 + a * b * x 7 * y 3,
    x 0 * y 5 + x 1 * y 4 + b * x 2 * y 7 - b * x 3 * y 6 - x 4 * y 1 + x 5 * y 0 + b * x 6 * y 3 - b * x 7 * y 2,
    x 0 * y 6 - a * x 1 * y 7 + x 2 * y 4 + a * x 3 * y 5 - x 4 * y 2 - a * x 5 * y 3 + x 6 * y 0 + a * x 7 * y 1,
    x 0 * y 7 - x 1 * y 6 + x 2 * y 5 + x 3 * y 4 - x 4 * y 3 - x 5 * y 2 + x 6 * y 1 + x 7 * y 0]

def para (x y : O K) : O K :=
  ![x 0 * y 0 + a * x 1 * y 1 + b * x 2 * y 2 - a * b * x 3 * y 3 + c * x 4 * y 4 - a * c * x 5 * y 5 - b * c * x 6 * y 6 + a * b * c * x 7 * y 7,
    -x 0 * y 1 - x 1 * y 0 - b * x 2 * y 3 + b * x 3 * y 2 - c * x 4 * y 5 + c * x 5 * y 4 - b * c * x 6 * y 7 + b * c * x 7 * y 6,
    -x 0 * y 2 + a * x 1 * y 3 - x 2 * y 0 - a * x 3 * y 1 - c * x 4 * y 6 + a * c * x 5 * y 7 + c * x 6 * y 4 - a * c * x 7 * y 5,
    -x 0 * y 3 + x 1 * y 2 - x 2 * y 1 - x 3 * y 0 - c * x 4 * y 7 + c * x 5 * y 6 - c * x 6 * y 5 + c * x 7 * y 4,
    -x 0 * y 4 + a * x 1 * y 5 + b * x 2 * y 6 - a * b * x 3 * y 7 - x 4 * y 0 - a * x 5 * y 1 - b * x 6 * y 2 + a * b * x 7 * y 3,
    -x 0 * y 5 + x 1 * y 4 + b * x 2 * y 7 - b * x 3 * y 6 - x 4 * y 1 - x 5 * y 0 + b * x 6 * y 3 - b * x 7 * y 2,
    -x 0 * y 6 - a * x 1 * y 7 + x 2 * y 4 + a * x 3 * y 5 - x 4 * y 2 - a * x 5 * y 3 - x 6 * y 0 + a * x 7 * y 1,
    -x 0 * y 7 - x 1 * y 6 + x 2 * y 5 + x 3 * y 4 - x 4 * y 3 - x 5 * y 2 + x 6 * y 1 - x 7 * y 0]

def norm (x : O K) : K :=
  x 0 ^ 2 - a * x 1 ^ 2 - b * x 2 ^ 2 + a * b * x 3 ^ 2 - c * x 4 ^ 2 + a * c * x 5 ^ 2 + b * c * x 6 ^ 2 - a * b * c * x 7 ^ 2

def polar (x y : O K) : K :=
  2 * x 0 * y 0 - a * 2 * x 1 * y 1 - b * 2 * x 2 * y 2 + a * b * 2 * x 3 * y 3 - c * 2 * x 4 * y 4 + a * c * 2 * x 5 * y 5 + b * c * 2 * x 6 * y 6 - a * b * c * 2 * x 7 * y 7

theorem dimension : Module.finrank K (O K) = 8 := by simp [O]

theorem para_eq (x y : O K) : para a b c x y = product a b c (bar x) (bar y) := by
  funext i
  fin_cases i <;> simp [para, product, bar] <;> ring

theorem bar_bar (x : O K) : bar (bar x) = x := by
  funext i
  fin_cases i <;> simp [bar]

theorem bar_norm (x : O K) : norm a b c (bar x) = norm a b c x := by
  simp [bar, norm]

end SerreConjectureIITrialityAndExceptional.Oct
