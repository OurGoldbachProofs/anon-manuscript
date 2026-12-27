module

public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

noncomputable def rad (n : ℕ) : ℕ := UniqueFactorizationMonoid.radical n

def Triple (a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ a + b = c ∧ a.Coprime b ∧ a.Coprime c ∧ b.Coprime c

theorem primitive {A B C : ℕ} (ha : 0 < A) (hb : 0 < B) (hs : A + B = C) :
    let d := Nat.gcd A B
    0 < d ∧ d ∣ C ∧ Nat.gcd d C = d ∧ Triple (A/d) (B/d) (C/d) := by
  let d := Nat.gcd A B
  have hd : 0 < d := Nat.gcd_pos_of_pos_left B ha
  have du : d ∣ A := Nat.gcd_dvd_left A B
  have dv : d ∣ B := Nat.gcd_dvd_right A B
  have dw : d ∣ C := hs ▸ dvd_add du dv
  have h1 := Nat.div_pos (Nat.le_of_dvd ha du) hd
  have h2 := Nat.div_pos (Nat.le_of_dvd hb dv) hd
  have eq : A/d + B/d = C/d := by
    apply Nat.eq_of_mul_eq_mul_left hd
    rw [mul_add, Nat.mul_div_cancel' du, Nat.mul_div_cancel' dv, Nat.mul_div_cancel' dw, hs]
  have h : (A/d).Coprime (B/d) := Nat.coprime_div_gcd_div_gcd hd
  refine ⟨hd, dw, Nat.gcd_eq_left dw, h1, h2, ?_, eq, h, ?_, ?_⟩
  · change 0 < C / d
    omega
  · rw [← eq]
    exact Nat.coprime_self_add_right.mpr h
  · rw [← eq]
    exact Nat.coprime_add_self_right.mpr h.symm

end Iwm
