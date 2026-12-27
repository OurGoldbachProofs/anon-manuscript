module

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmCarry

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

theorem integer_trajectory {x : ℝ} (h : ZNumber x) (n : ℕ) :
    whole 3 2 x n = path ⌊x⌋₊ n := by
  induction n with
  | zero => simp [whole,orbit,path]
  | succ n ih => rw [forced_jump h.1.le (h.2 n) (h.2 _), ih, path]

theorem fractional_trajectory {x : ℝ} (h : ZNumber x) (n : ℕ) :
    3 * frac 3 2 x n = (bit ⌊x⌋₊ n:ℝ) + 2 * frac 3 2 x (n+1) := by
  have eq := carry_equation h.1.le n
  rw [integer_trajectory h, integer_trajectory h, path] at eq
  have hh : 2 * (jump (path ⌊x⌋₊ n):ℝ) = 3 * (path ⌊x⌋₊ n:ℝ) + (bit ⌊x⌋₊ n:ℝ) := by
    exact_mod_cast jump_spec (path ⌊x⌋₊ n)
  linarith

theorem parity_cut {x : ℝ} (h : ZNumber x) (n : ℕ) :
    bit ⌊x⌋₊ n = 1 ↔ 1/3 ≤ frac 3 2 x n := by
  have eq := fractional_trajectory h n
  have hh : bit ⌊x⌋₊ n = 0 ∨ bit ⌊x⌋₊ n = 1 := by unfold bit; omega
  have h0 : 0 ≤ frac 3 2 x (n+1) := Int.fract_nonneg _
  rcases hh with hh|hh <;> rw [hh] at eq ⊢ <;> norm_num at eq ⊢ <;> linarith [h.2 (n+1)]

theorem odd_followed_by_even {x : ℝ} (h : ZNumber x) (n : ℕ)
    (ho : bit ⌊x⌋₊ n = 1) : bit ⌊x⌋₊ (n+1) = 0 := by
  have eq := fractional_trajectory h n
  rw [ho, Nat.cast_one] at eq
  have hh : ¬ bit ⌊x⌋₊ (n+1) = 1 := by
    rw [parity_cut h]
    linarith [h.2 n]
  unfold bit at *
  omega

end Iwm
