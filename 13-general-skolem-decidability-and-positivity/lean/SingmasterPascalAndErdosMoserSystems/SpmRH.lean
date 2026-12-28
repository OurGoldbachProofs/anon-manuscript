module

public import SingmasterPascalAndErdosMoserSystems.SpmCriticalCount

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

/-- Riemann–Hurwitz integer for an irreducible separated-variable curve
with simple critical points. The geometric comparison is external. -/
noncomputable def rhGenus (k l : ℕ) : ℕ :=
  ((k-1)*l + 2 - (2 * common k l + k + k.gcd l)) / 2

theorem rh_large {k l : ℕ} (hk : 4 ≤ k) (hl : k < l) :
    2 ≤ rhGenus k l := by
  have h := common_le (k := k) (by omega) hl
  unfold rhGenus
  by_cases e : l = 5
  · have f : k = 4 := by omega
    subst k
    subst l
    rw [show Nat.gcd 4 5 = 1 by decide]
    omega
  have a := Nat.gcd_le_left l (show 0 < k by omega)
  have b := Nat.mul_le_mul_left (k-1) (by omega : 6 ≤ l)
  omega

theorem rh_cubic {l : ℕ} (hl : 3 < l) : 2 ≤ rhGenus 3 l := by
  have h := smooth_common (triple_genus hl).1
  have a := Nat.gcd_le_left l (show 0 < 3 by decide)
  unfold rhGenus
  omega

theorem rh_quad {l : ℕ} (hl : 2 < l) : rhGenus 2 l = (l-1) / 2 := by
  have h := smooth_common (quadratic_smooth hl)
  have a := Nat.gcd_le_left l (show 0 < 2 by decide)
  have b := Nat.gcd_pos_of_pos_left l (show 0 < 2 by decide)
  have c := Nat.gcd_dvd_right 2 l
  unfold rhGenus
  rcases show Nat.gcd 2 l = 1 ∨ Nat.gcd 2 l = 2 by omega with e | e
  · omega
  · rw [e] at c
    omega

theorem rh_classification {k l : ℕ} (hk : 2 ≤ k) (hl : k < l) :
    (rhGenus k l = 1 ↔ k = 2 ∧ l ≤ 4) ∧
    (2 ≤ rhGenus k l ↔ 3 ≤ k ∨ 5 ≤ l) := by
  rcases show k = 2 ∨ k = 3 ∨ 4 ≤ k by omega with rfl | rfl | h
  · rw [rh_quad hl]
    omega
  · have := rh_cubic hl
    omega
  · have := rh_large h hl
    omega

end Spm
