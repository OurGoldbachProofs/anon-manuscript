import ZariskiCancellationCharZeroDimThree.ZczLFactors
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Danielewski

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable [IsDomain A] [CharZero A] {D : Derivation k A A}

/-- Nonzero differentiation strictly lowers the order, so divisibility by the
derivative imposes a strict order inequality. -/
theorem order_strict (hD : IsLND D) {a b : A} {m n : ℕ} (ha : HasLndOrder D a m)
    (hb : HasLndOrder D b n) (hne : D b ≠ 0) (hd : a ∣ D b) : m < n := by
  obtain ⟨c, hc⟩ := hd
  obtain ⟨r, hr⟩ := exists_lndOrder hD (right_ne_zero_of_mul (hc ▸ hne : a*c ≠ 0))
  cases n with
  | zero => exact False.elim (hne hb.2)
  | succ n =>
    have hb' := lndOrder_drop hb
    rw [hc] at hb'
    rw [lndOrder_unique hb' (lndOrder_product ha hr)]
    exact Nat.lt_succ_of_le (Nat.le_add_right m r)

theorem no_order_cycle (hD : IsLND D) {a b : A}
    (ha : D a ≠ 0) (hb : D b ≠ 0) (hab : a ∣ D b) (hba : b ∣ D a) : False := by
  obtain ⟨m, hm⟩ := exists_lndOrder hD (show a ≠ 0 from fun h => ha (h ▸ map_zero D))
  obtain ⟨n, hn⟩ := exists_lndOrder hD (show b ≠ 0 from fun h => hb (h ▸ map_zero D))
  exact Nat.lt_asymm (order_strict hD hm hn hb hab) (order_strict hD hn hm ha hba)

theorem pell_differentiate {a b d : A} (h : a^2*b = d^2-1) (hb : D b = 0) :
    d * D d = a*b * D a := by
  have e := congrArg D h
  rw [pow_two, pow_two, D.leibniz, D.leibniz, hb, map_sub, D.leibniz, D.map_one_eq_zero] at e
  simp only [smul_eq_mul] at e
  apply mul_left_cancel₀ (two_ne_zero (α := A))
  linear_combination -e

/-- The fixed-coefficient Pell equation cannot move along a locally nilpotent flow. -/
theorem pell_fixed (hD : IsLND D) {a b d : A} (h : a^2*b = d^2-1) (hb : D b = 0)
    (hne : b ≠ 0) : D a = 0 ∧ D d = 0 := by
  have e := pell_differentiate h hb
  let w := d*D a-a*D d
  have ea : D a = d*w := by
    unfold w
    linear_combination D a * h + a * e
  have ed : D d = a*b*w := by
    unfold w
    linear_combination D d * h + d * e
  by_cases ha : D a = 0
  · refine ⟨ha, ?_⟩
    by_cases hd : d = 0
    · rw [hd, map_zero]
    · rw [ha, mul_zero] at e
      exact (mul_eq_zero.mp e).resolve_left hd
  have hd : D d ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at e
    have hz' := (mul_eq_zero.mp e.symm).resolve_right ha
    have ha' := (mul_eq_zero.mp hz').resolve_right hne
    exact ha (by rw [ha', map_zero])
  exact False.elim (no_order_cycle hD ha hd ⟨b*w, by rw [ed, mul_assoc]⟩ ⟨w, ea⟩)

end ZariskiCancellationCharZeroDimThree.Danielewski
