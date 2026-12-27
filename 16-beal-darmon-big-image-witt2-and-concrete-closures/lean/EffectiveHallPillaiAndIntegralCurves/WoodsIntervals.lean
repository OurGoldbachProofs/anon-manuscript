import Mathlib
import EffectiveHallPillaiAndIntegralCurves.RadicalDescent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveHallPillaiAndIntegralCurves.WoodsIntervals

/-- One-sided prime support containment on three adjacent terms. -/
def contained (x y : ℕ) : Prop :=
  ∀ i : ℕ, i ≤ 2 → ∀ p : ℕ, p.Prime → p ∣ y+i → p ∣ x+i

theorem difference {x y : ℕ} (h : contained x y) {i : ℕ} (hi : i ≤ 2)
    {p : ℕ} (pr : p.Prime) (hd : p ∣ y+i) : p ∣ y-x := by
  have r := Nat.dvd_sub hd (h i hi p pr hd)
  rwa [Nat.add_sub_add_right] at r

theorem blockRad {x y : ℕ} (lt : x < y) (h : contained x y) :
    Interfaces.rad (1*(y*(y+2))*(y+1)^2) ∣ y-x := by
  apply RadicalDescent.detect (by omega)
  intro p pr hd
  rcases hd with h₁ | h₂ | h₃
  · exact (pr.not_dvd_one h₁).elim
  · rcases pr.dvd_mul.mp h₂ with a | b
    · exact difference h (i := 0) (by decide) pr a
    · exact difference h (i := 2) le_rfl pr b
  · exact difference h (i := 1) (by decide) pr (pr.dvd_of_dvd_pow h₃)

theorem threshold (abc : Interfaces.EffectiveABC) {x y : ℕ}
    (lt : x < y) (h : contained x y) :
    (y+1)^2 ≤ Interfaces.threshold (1/2) := by
  have hy : 0 < y := by omega
  have r := abc.estimate (1/2) (by norm_num) 1 (y*(y+2)) ((y+1)^2)
    (by decide) (by positivity) (by positivity) (Nat.coprime_one_left _) (by ring)
  rcases le_max_iff.mp r with a | b
  · exact_mod_cast a
  · have hr := Nat.le_of_dvd (by omega : 0 < y-x) (blockRad lt h)
    have h₁ : (Interfaces.rad (1*(y*(y+2))*(y+1)^2) : ℝ) ≤ (y:ℝ) := by
      exact_mod_cast hr.trans (Nat.sub_le _ _)
    have h₂ := Real.rpow_le_rpow (by positivity) h₁ (by norm_num : (0:ℝ) ≤ 1+1/2)
    have h₃ := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ y by exact_mod_cast hy)
      (by norm_num : (1:ℝ)+1/2 ≤ (2:ℕ))
    rw [Real.rpow_natCast] at h₃
    have hl := b.trans (h₂.trans h₃)
    push_cast at hl
    nlinarith

theorem boundedWidth (x y k : ℕ) (lt : x < y)
    (h : ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ y+i → p ∣ x+i)
    {p : ℕ} (pr : p.Prime) (hp : y-x < p) : k < p := by
  by_contra! he
  let i := p - y%p
  have hi : i ≤ k := (Nat.sub_le _ _).trans he
  have hd : p ∣ y+i := by
    refine ⟨y/p+1, ?_⟩
    have hr := Nat.mod_lt y pr.pos
    have hm := Nat.mod_add_div y p
    rw [Nat.mul_add, Nat.mul_one]
    unfold i
    omega
  have hem := Nat.dvd_sub hd (h i hi p pr hd)
  rw [Nat.add_sub_add_right] at hem
  exact (Nat.not_le.mpr hp) (Nat.le_of_dvd (by omega) hem)

end EffectiveHallPillaiAndIntegralCurves.WoodsIntervals

#print axioms EffectiveHallPillaiAndIntegralCurves.WoodsIntervals.difference
#print axioms EffectiveHallPillaiAndIntegralCurves.WoodsIntervals.blockRad
#print axioms EffectiveHallPillaiAndIntegralCurves.WoodsIntervals.threshold
#print axioms EffectiveHallPillaiAndIntegralCurves.WoodsIntervals.boundedWidth
