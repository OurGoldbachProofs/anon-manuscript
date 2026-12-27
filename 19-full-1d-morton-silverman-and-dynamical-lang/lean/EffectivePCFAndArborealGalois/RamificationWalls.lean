import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectivePCFAndArborealGalois.RamificationWalls

theorem power_formula {R : Type*} [Monoid R] (z : R) (n : ℕ) :
    (fun t : R => t^2)^[n] z = z^(2^n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, ← pow_mul, pow_succ]

theorem power_support (z : ℤ) {p : ℤ} (hp : Prime p) (n : ℕ) :
    p ∣ (fun t : ℤ => t^2)^[n] z ↔ p ∣ z := by
  rw [power_formula]
  exact ⟨hp.dvd_of_dvd_pow, fun h => dvd_pow h (by positivity)⟩

theorem chebyshev_formula {K : Type*} [Field K] (z : K) (hz : z ≠ 0) (n : ℕ) :
    (fun t : K => t^2-2)^[n] (z+z⁻¹) = z^(2^n) + (z^(2^n))⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ (2 : ℕ) n, pow_mul]
    have hn := pow_ne_zero (2^n) hz
    field_simp
    ring

theorem chebyshev_zero {K : Type*} [Field K] (z : K) (hz : z ≠ 0) (n : ℕ) :
    (fun t : K => t^2-2)^[n] (z+z⁻¹) = 0 ↔ z^(2^(n+1)) = -1 := by
  rw [chebyshev_formula z hz, pow_succ, pow_mul, ← mul_eq_zero_iff_right (pow_ne_zero (2^n) hz)]
  rw [add_mul, inv_mul_cancel₀ (pow_ne_zero (2^n) hz), sq]
  exact eq_neg_iff_add_eq_zero.symm

theorem period_repetition (x : ℤ) (n : ℕ) :
    (fun t : ℤ => t^2-1)^[n+2] x = (fun t : ℤ => t^2-1)^[n] (x^2 * (x^2-2)) := by
  rw [Function.iterate_add_apply]
  congr 1
  simp [Function.iterate_succ_apply']
  ring

theorem period_zero (n : ℕ) :
    (fun t : ℤ => t^2-1)^[2*n] 0 = 0 ∧
    (fun t : ℤ => t^2-1)^[2*n+1] 0 = -1 := by
  have h : (fun t : ℤ => t^2-1)^[2*n] 0 = 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ, period_repetition]; simpa using ih
  exact ⟨h, by rw [Function.iterate_succ_apply', h]; norm_num⟩

def towerDisc (b c : ℚ) : ℕ → ℚ
  | 0 => 1
  | n+1 => (if n = 0 then -1 else 1) * 2^(2^(n+1)) * towerDisc b c n ^ 2 *
      (fun x : ℚ => x^2+b*x+c)^[n+1] (-b/2)

theorem first_disc (b c : ℚ) : towerDisc b c 1 = b^2-4*c := by
  simp [towerDisc]
  ring

theorem multiple_roots (n : ℕ) : towerDisc 0 (-1) (n+2) = 0 := by
  induction n with
  | zero => norm_num [towerDisc, Function.iterate_succ_apply']
  | succ n ih => rw [towerDisc, ih]; simp

theorem odoni_check :
    (fun x : ℚ => x^2-x+1)^[3] (1/2) = 217/256 ∧
    (fun x : ℚ => x^2-x+1)^[3] (1/2) ≠ 193/256 := by
  norm_num [Function.iterate_succ_apply']

theorem early_relation :
    ((fun x : ℚ => x^2+3)^[2] 0) * ((fun x : ℚ => x^2+3)^[3] 0) = 42^2 ∧
    IsSquare (-(-4 : ℚ)) := by
  refine ⟨?_, 2, ?_⟩ <;> norm_num [Function.iterate_succ_apply']

theorem binary_discrepancy :
    1 - (1 - (1 : ℚ) / 2)^2 = 3/4 ∧ 1 - (1 - (1 : ℚ) / 2)^2 ≠ 1/2 := by
  norm_num

theorem degree_deficit (n : ℕ) (hn : 3 ≤ n) :
    2^(n-1) * 2^(n+1) ≤ (2:ℕ)^(2^n-1) := by
  have e : 2*n+1 ≤ 2^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n h ih => rw [pow_succ]; omega
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end EffectivePCFAndArborealGalois.RamificationWalls

#print axioms EffectivePCFAndArborealGalois.RamificationWalls.power_formula
#print axioms EffectivePCFAndArborealGalois.RamificationWalls.power_support
#print axioms EffectivePCFAndArborealGalois.RamificationWalls.chebyshev_formula
#print axioms EffectivePCFAndArborealGalois.RamificationWalls.chebyshev_zero
#print axioms EffectivePCFAndArborealGalois.RamificationWalls.period_repetition
#print axioms EffectivePCFAndArborealGalois.RamificationWalls.period_zero
#print axioms EffectivePCFAndArborealGalois.RamificationWalls.first_disc
#print axioms EffectivePCFAndArborealGalois.RamificationWalls.multiple_roots
#print axioms EffectivePCFAndArborealGalois.RamificationWalls.odoni_check
#print axioms EffectivePCFAndArborealGalois.RamificationWalls.early_relation
#print axioms EffectivePCFAndArborealGalois.RamificationWalls.binary_discrepancy
#print axioms EffectivePCFAndArborealGalois.RamificationWalls.degree_deficit
