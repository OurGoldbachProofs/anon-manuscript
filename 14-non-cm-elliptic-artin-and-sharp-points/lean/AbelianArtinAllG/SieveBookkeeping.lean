import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Cast.Order

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace AbelianArtinAllG.SieveBookkeeping

theorem mobius_loss (s j : ℕ) (h : j ≤ s) :
    2*j*(s-j) + j*(j-1) ≤ s*(s-1) := by
  rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_sub, Nat.mul_one, Nat.mul_one]
  have hj : j ≤ j*j := Nat.le_mul_self _
  have hs : s ≤ s*s := Nat.le_mul_self _
  have hp : 2*j*j ≤ 2*j*s := Nat.mul_le_mul_left _ h
  have eq : s*s + j*j = 2*j*s+(s-j)*(s-j) := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    ring
  have hr : (s-j) ≤ (s-j)*(s-j) := Nat.le_mul_self _
  simp only [mul_assoc] at hp eq ⊢
  omega

theorem orbit_absorption (s : ℕ) :
    s + 2*(s*(s-1)/2) = s*s := by
  have even : 2 ∣ s*(s-1) := by
    rcases Nat.even_or_odd s with ⟨u,hu⟩|⟨u,hu⟩
    · exact dvd_mul_of_dvd_left ⟨u, by omega⟩ _
    · exact dvd_mul_of_dvd_right ⟨u, by omega⟩ _
  rw [Nat.mul_div_cancel' even, Nat.mul_sub, Nat.mul_one, Nat.add_sub_of_le (Nat.le_mul_self s)]

theorem first_crossing (p a T : ℕ) (hp : p ≤ T) (ha : a ≤ T) (cross : T < p*a) :
    T < p*a ∧ p*a ≤ T^2 := ⟨cross, by rw [sq]; exact Nat.mul_le_mul hp ha⟩

theorem tv_budget {g m : ℚ} (hg : 1 ≤ g) (hm : 4*g ≤ m) :
    (1:ℚ)/8 ≤ (m-2*g)/(16*g) ∧ 1/2 + 2*g*(1/(8*g)) = 3/4 := by
  have gp : 0 < g := by linarith
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · field_simp
    ring

theorem ideal_balance {g d r : ℚ} (hg : 0 < g) (hr : 0 < r) :
    (g - d/(4*g)) * (1/g + 2/r) < 1 ↔ 8*g^3 - 2*d*g < r*d := by
  field_simp
  constructor <;> intro t <;> linarith

theorem product_gain {g r k : ℚ} (hg : 0 < g) (hr : 0 < r) (hk : 0 < k) :
    let D := k*g*r+r+2*g
    let z := g*(r+4*g)/(2*D)
    (1/2+k*z = (g-z)*(1/g+2/r)) ∧
    1-(1/2+k*z) = (r-(4*k*g^2-2*g))/(2*D) := by
  dsimp
  constructor <;> field_simp <;> ring

theorem tail_threshold {g r k : ℚ} (hg : 0 < g) (hr : 0 < r) (hk : 0 < k) :
    (g-1/(2*k))*(1/g+2/r)<1 ↔ 4*k*g^2-2*g<r := by
  field_simp
  constructor <;> intro t <;> linarith

end AbelianArtinAllG.SieveBookkeeping

#print axioms AbelianArtinAllG.SieveBookkeeping.mobius_loss
#print axioms AbelianArtinAllG.SieveBookkeeping.orbit_absorption
#print axioms AbelianArtinAllG.SieveBookkeeping.first_crossing
#print axioms AbelianArtinAllG.SieveBookkeeping.tv_budget
#print axioms AbelianArtinAllG.SieveBookkeeping.ideal_balance
#print axioms AbelianArtinAllG.SieveBookkeeping.product_gain
#print axioms AbelianArtinAllG.SieveBookkeeping.tail_threshold
