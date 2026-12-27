module

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmOrbit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

def jump (m : ℕ) := (3*m+1)/2

def path (m : ℕ) : ℕ → ℕ
  | 0 => m
  | n+1 => jump (path m n)

def bit (m n : ℕ) := path m n % 2

theorem jump_spec (m : ℕ) : 2 * jump m = 3*m + m%2 := by
  unfold jump
  omega

theorem path_shift (m n : ℕ) : path (jump m) n = path m (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [path, ih]; rfl

theorem path_add (m i j : ℕ) : path (path m i) j = path m (i+j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [path, ih]; rfl

theorem carry_equation {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    2 * ((whole 3 2 x (n+1):ℝ) + frac 3 2 x (n+1)) =
      3 * ((whole 3 2 x n:ℝ) + frac 3 2 x n) := by
  rw [decomposition hx, decomposition hx]
  simpa only [Nat.cast_ofNat] using orbit_step (p := 3) (q := 2) (n := n) (x := x) (by decide)

theorem forced_jump {x : ℝ} {n : ℕ} (hx : 0 ≤ x)
    (h : frac 3 2 x n < 1/2) (h' : frac 3 2 x (n+1) < 1/2) :
    whole 3 2 x (n+1) = jump (whole 3 2 x n) := by
  have h1 : 0 ≤ frac 3 2 x n := Int.fract_nonneg _
  have h2 : 0 ≤ frac 3 2 x (n+1) := Int.fract_nonneg _
  have a : 3 * whole 3 2 x n < 2 * whole 3 2 x (n+1) + 1 := by
    exact_mod_cast (by linarith [carry_equation hx n] :
      3 * (whole 3 2 x n:ℝ) < 2 * (whole 3 2 x (n+1):ℝ) + 1)
  have b : 2 * whole 3 2 x (n+1) < 3 * whole 3 2 x n + 2 := by
    exact_mod_cast (by linarith [carry_equation hx n] :
      2 * (whole 3 2 x (n+1):ℝ) < 3 * (whole 3 2 x n:ℝ) + 2)
  unfold jump
  omega

end Iwm
