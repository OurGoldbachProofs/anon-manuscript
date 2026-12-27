module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

noncomputable def orbit (p q : ℕ) (x : ℝ) (n : ℕ) := x * ((p:ℝ)/q)^n

noncomputable def frac (p q : ℕ) (x : ℝ) (n : ℕ) := Int.fract (orbit p q x n)

noncomputable def whole (p q : ℕ) (x : ℝ) (n : ℕ) := ⌊orbit p q x n⌋₊

def Window (p q : ℕ) (x t : ℝ) : Prop := 0 < x ∧ ∀ n, frac p q x n < t

def ZNumber (x : ℝ) := Window 3 2 x (1/2)

theorem decomposition {p q n : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    (whole p q x n:ℝ) + frac p q x n = orbit p q x n := by
  have hp : 0 ≤ orbit p q x n := by unfold orbit; positivity
  unfold whole frac Int.fract
  rw [← Int.natCast_floor_eq_floor hp, Int.cast_natCast]
  ring

theorem orbit_step {p q n : ℕ} {x : ℝ} (hq : 0 < q) :
    (q:ℝ)*orbit p q x (n+1) = p*orbit p q x n := by
  unfold orbit
  rw [pow_succ]
  field_simp

theorem expanding {p q : ℕ} (hq : 0 < q) (hp : q < p) : (1:ℝ) < (p:ℝ)/q :=
  (one_lt_div (by positivity)).mpr (by exact_mod_cast hp)

theorem eventually_large {p q : ℕ} {x : ℝ} (hq : 0 < q) (hp : q < p) (hx : 0 < x)
    (C : ℝ) : ∃ N : ℕ, ∀ n ≥ N, C < orbit p q x n := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (C/x) (expanding hq hp)
  refine ⟨N, fun n hn => ?_⟩
  rw [orbit, mul_comm]
  exact (div_lt_iff₀ hx).mp (hN.trans_le (pow_le_pow_right₀ (expanding hq hp).le hn))

theorem floor_gap {p q : ℕ} {x : ℝ} (hq : 0 < q) (hp : q < p) (hx : 0 < x) :
    ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → i < j → whole p q x i < whole p q x j := by
  have h := expanding hq hp
  obtain ⟨N,hN⟩ := eventually_large hq hp hx (1/((p:ℝ)/q-1))
  refine ⟨N, fun i j hi hij => ?_⟩
  have h1 := (div_lt_iff₀ (sub_pos.mpr h)).mp (hN i hi)
  have hi' : orbit p q x i + 1 < orbit p q x (i+1) := by
    unfold orbit at *
    rw [pow_succ]
    linarith
  have ht : orbit p q x (i+1) ≤ orbit p q x j :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.le hij) hx.le
  have hi0 : 0 ≤ orbit p q x i := by unfold orbit; positivity
  apply Nat.le_floor
  push_cast
  exact (add_le_add_left (Nat.floor_le hi0) 1).trans (hi'.le.trans ht)

end Iwm
