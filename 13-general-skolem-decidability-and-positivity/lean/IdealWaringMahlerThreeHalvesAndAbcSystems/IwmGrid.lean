module

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmSpread

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

theorem integral_step {x : ℝ} {p q n : ℕ} (hq : 0 < q) (h : Window p q x (1/(q:ℝ)))
    (he : frac p q x n = 0) : frac p q x (n+1) = 0 := by
  have hp := orbit_step (p := p) (x := x) (n := n) hq
  rw [← decomposition h.1.le, ← decomposition h.1.le, he, add_zero] at hp
  have h0 : 0 ≤ frac p q x (n+1) := Int.fract_nonneg _
  have ht := (lt_div_iff₀ (by positivity)).mp (h.2 (n+1))
  have eq : p*whole p q x n = q*whole p q x (n+1) := by
    apply nat_near
    push_cast
    rw [abs_lt]
    constructor <;> nlinarith only [hp, ht, mul_nonneg (Nat.cast_nonneg q : 0 ≤ (q:ℝ)) h0]
  have hh : (p:ℝ)*whole p q x n = (q:ℝ)*whole p q x (n+1) := by exact_mod_cast eq
  exact (mul_eq_zero.mp (by linarith : (q:ℝ)*frac p q x (n+1) = 0)).resolve_left (by positivity)

theorem no_integral_visit {p q n : ℕ} {x : ℝ} (hq : 1 < q) (hp : q < p)
    (hc : p.Coprime q) (h : Window p q x (1/(q:ℝ))) : frac p q x n ≠ 0 := by
  intro hf
  have hz (i : ℕ) (hi : n ≤ i) : frac p q x i = 0 := by
    induction i, hi using Nat.le_induction with
    | base => exact hf
    | succ i _ ih => exact integral_step (by omega) h ih
  have pp : 0 < p := by omega
  apply no_narrow_tail (N := n) (t := 1/(p:ℝ)/2) hq hp hc h.1
    (half_lt_self (by positivity))
  intro i j hi hj
  rw [hz _ hi,hz _ hj, sub_self,abs_zero]
  positivity

theorem no_integer {p q m : ℕ} (hq : 1 < q) (hp : q < p) (hc : p.Coprime q) :
    ¬ Window p q (m:ℝ) (1/(q:ℝ)) := by
  intro h
  apply no_integral_visit (n := 0) hq hp hc h
  simp [frac,orbit]

end Iwm
