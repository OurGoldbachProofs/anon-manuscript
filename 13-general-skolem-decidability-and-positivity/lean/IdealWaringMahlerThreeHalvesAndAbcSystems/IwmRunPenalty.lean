module

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmRuns
public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmUniqueness

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

theorem log_budget {D e n g C L r : ℝ} (hd : 0 < D) (he : 0 < e)
    (hg : 0 ≤ g)
    (height : D*(1-e)*(n*Real.log 3-g) ≤ C + D*(n*Real.log 3-2*g) + r)
    (cost : r + L < 0) :
    L + D*g < C + (D*Real.log 3*e)*n := by
  linarith only [height,cost,mul_nonneg (mul_pos hd he).le hg]

theorem coordinate {x : ℝ} (h : ZNumber x) (n : ℕ) :
    0 < whole 3 2 x n ∧ x*(3/2:ℝ)^n - whole 3 2 x n = frac 3 2 x n := by
  constructor
  · rw [integer_trajectory h]
    induction n with
    | zero => exact positive_seed h
    | succ i ih => exact ih.trans (jump_increases ih)
  · have he := decomposition (p := 3) (q := 2) (n := n) h.1.le
    simp only [orbit,Nat.cast_ofNat] at he
    linarith

theorem log_gcd_nonneg (n m : ℕ) : 0 ≤ Real.log (Nat.gcd (3^n) m) :=
  Real.log_nonneg (by exact_mod_cast Nat.gcd_pos_of_pos_left m (by positivity : 0 < (3:ℕ)^n))

end Iwm
