module

public import SingmasterPascalAndErdosMoserSystems.SpmEmReflect
public import SingmasterPascalAndErdosMoserSystems.SpmEmResidue

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm.Em

theorem Solution.double_minus {m k : ℕ} (h : Solution m k) (hm : 3 < m) :
    Local (2 * m - 1) 2 k := by
  intro p hp hd
  have hn : p ≠ 2 := by rintro rfl; omega
  have hn2 : ¬p ∣ 2 := fun hx => hn ((Nat.dvd_prime Nat.prime_two).mp hx |>.resolve_left hp.ne_one)
  have hmn : ¬p ∣ m := by
    intro hx
    have := Nat.dvd_sub (dvd_mul_of_dvd_right hx 2) hd
    rw [show 2 * m - (2 * m - 1) = 1 by omega] at this
    exact hp.not_dvd_one this
  apply local_fermat hp hd h.2.1 hn2 hmn
  have he : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
  rw [he] at hd ⊢
  rw [reflect_odd hd (h.even hm) h.2.1, Nat.sub_add_cancel h.1, h.2.2,
    Nat.cast_pow, Nat.cast_ofNat]

theorem Solution.double_plus {m k : ℕ} (h : Solution m k) (hm : 3 < m) :
    Local (2 * m + 1) 4 k := by
  intro p hp hd
  have hn : p ≠ 2 := by rintro rfl; omega
  have hn2 : ¬p ∣ 2 := fun hx => hn ((Nat.dvd_prime Nat.prime_two).mp hx |>.resolve_left hp.ne_one)
  have hn4 : ¬p ∣ 4 := fun hx => hn2 (hp.dvd_of_dvd_pow (n := 2) hx)
  have hmn : ¬p ∣ m := fun hx =>
    hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_right hx 2)).mp hd)
  apply local_fermat hp hd h.2.1 hn4 hmn
  rw [reflect_odd hd (h.even hm) h.2.1, h.plus_sum, Nat.cast_mul, Nat.cast_pow]
  push_cast
  ring

end Spm.Em
