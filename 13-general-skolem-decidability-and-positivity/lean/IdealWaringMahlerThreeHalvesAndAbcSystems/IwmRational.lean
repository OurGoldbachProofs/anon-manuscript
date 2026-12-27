module
public import Mathlib.Algebra.Order.Floor.Semifield

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmGrid

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

theorem rational_orbit {a b p q : ℕ} (n : ℕ) :
    orbit p q ((a:ℝ)/b) n = (↑(a*p^n:ℕ):ℝ) / ↑(b*q^n:ℕ) := by
  unfold orbit
  rw [div_pow,div_mul_div_comm]
  push_cast
  rfl

theorem rational_fraction {a b p q : ℕ} (hb : 0 < b) (hq : 0 < q) (n : ℕ) :
    frac p q ((a:ℝ)/b) n = (↑((a*p^n) % (b*q^n):ℕ):ℝ) / ↑(b*q^n:ℕ) := by
  have he := decomposition (p := p) (q := q) (n := n)
    (by positivity : 0 ≤ (a:ℝ)/b)
  unfold whole at he
  rw [rational_orbit,Nat.floor_div_natCast,Nat.floor_natCast] at he
  have hh := congrArg (Nat.cast (R := ℝ)) (Nat.div_add_mod (a*p^n) (b*q^n))
  rw [Nat.cast_add,Nat.cast_mul (b*q^n)] at hh
  have hp : (0:ℝ) < ↑(b*q^n:ℕ) := by positivity
  rw [eq_div_iff hp.ne']
  rw [← eq_sub_iff_add_eq' ] at he
  rw [he,sub_mul,div_mul_cancel₀ _ hp.ne']
  linarith

theorem rational_test {a b p q : ℕ} (ha : 0 < a) (hb : 0 < b) (hq : 0 < q) :
    Window p q ((a:ℝ)/b) (1/(q:ℝ)) ↔
      ∀ n : ℕ, (a*p^n) % (b*q^n)*q < b*q^n := by
  rw [Window, and_iff_right (by positivity : 0 < (a:ℝ)/b)]
  apply forall_congr'
  intro n
  rw [rational_fraction hb hq, div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  norm_cast

theorem no_grid_rational {a b p q n : ℕ} (hb : 0 < b) (hq : 1 < q) (hp : q < p)
    (hc : p.Coprime q) (h : b*q^n ∣ a*p^n) :
    ¬ Window p q ((a:ℝ)/b) (1/(q:ℝ)) := by
  intro hw
  apply no_integral_visit (n := n) hq hp hc hw
  rw [rational_fraction hb (by omega), Nat.mod_eq_zero_of_dvd h,Nat.cast_zero,zero_div]

end Iwm
