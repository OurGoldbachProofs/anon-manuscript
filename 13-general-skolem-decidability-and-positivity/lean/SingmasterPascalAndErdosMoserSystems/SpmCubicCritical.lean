module

public import SingmasterPascalAndErdosMoserSystems.SpmEnvelope
public import SingmasterPascalAndErdosMoserSystems.SpmInterlace
public import SingmasterPascalAndErdosMoserSystems.SpmCurve

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

theorem cubic_value {x : ℂ} (hx : (descPochhammer ℂ 3).derivative.eval x = 0) :
    27 * ((descPochhammer ℂ 3).eval x)^2 = 4 := by
  have a : 3 * (x - 1)^2 - 1 = 0 := by
    norm_num [descPochhammer_succ_right, Polynomial.derivative_mul] at hx
    linear_combination hx
  norm_num [descPochhammer_succ_eval]
  linear_combination (9*(x-1)^4 - 15*(x-1)^2 + 4) * a

theorem strip_sixteen {l : ℕ} (hl : 4 ≤ l) {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ l - 1) :
    16 * |(descPochhammer ℝ l).eval x| ≤ l.factorial := by
  induction l, hl using Nat.le_induction generalizing x with
  | base =>
    obtain ⟨y,a,b,c⟩ := strip_step (k := 3) (by decide) hx (by norm_num at hy ⊢; exact hy)
    obtain ⟨z,d,e,f⟩ := strip_step (k := 2) (by decide) a (by norm_num at b ⊢; exact b)
    have g := strip_envelope (k := 2) (by decide) d e
    norm_num [Nat.factorial] at c f g ⊢
    linarith
  | succ k hk ih =>
    obtain ⟨y,a,b,c⟩ := strip_step (k := k) (by omega) hx (by push_cast at hy; linarith)
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    nlinarith only [c, mul_le_mul_of_nonneg_left (ih a b) (Nat.cast_nonneg (α := ℝ) k),
      Nat.cast_nonneg (α := ℝ) k.factorial]

theorem cubic_smooth {l : ℕ} (hl : 4 ≤ l) {x y : ℂ}
    (h : curveEq 3 l x y) (hx : (descPochhammer ℂ 3).derivative.eval x = 0) :
    (descPochhammer ℂ l).derivative.eval y ≠ 0 := by
  intro hy
  obtain ⟨z, rfl, hz, hu⟩ := complex_critical (l := l) (by omega) hy
  have e : (descPochhammer ℂ l).eval (z : ℂ) =
      Complex.ofRealHom ((descPochhammer ℝ l).eval z) := by
    rw [← descPochhammer_map Complex.ofRealHom]
    exact Polynomial.eval_map_apply Complex.ofRealHom z
  unfold curveEq at h
  rw [e] at h
  norm_num [Nat.factorial] at h
  have v : (4 : ℂ) * (l.factorial : ℂ)^2 =
      27 * (6 * Complex.ofReal ((descPochhammer ℝ l).eval z))^2 := by
    rw [← h, mul_pow, ← cubic_value hx]
    ring
  have vr : (4 : ℝ) * (l.factorial : ℝ)^2 = 27 * (6 * (descPochhammer ℝ l).eval z)^2 := by
    exact_mod_cast v
  have hb := pow_le_pow_left₀ (by positivity) (strip_sixteen hl hz.le hu.le) 2
  rw [mul_pow, sq_abs] at hb
  nlinarith only [vr, hb, show (0 : ℝ) < (l.factorial : ℝ)^2 by positivity]

end Spm
