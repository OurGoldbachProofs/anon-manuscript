import HassePolynomialMethod.ConfluentCycle

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace HassePolynomialMethod
open Polynomial Finset

variable {K : Type*} [Field K] {q : ℕ}

theorem slice_add (q b : ℕ) (P Q : K[X]) :
    slice q b (P + Q) = slice q b P + slice q b Q := by
  rw [slice,add_modByMonic,coeff_add]
  rfl

theorem slice_sub (q b : ℕ) (P Q : K[X]) :
    slice q b (P - Q) = slice q b P - slice q b Q := by
  simp only [slice,← modByMonicHom_apply,map_sub,coeff_sub]

theorem rotate (r : ℕ) (P : K[X]) {b : ℕ} (hb : b < q) :
    slice q ((r+b)%q) (X ^ r * P) = slice q b P := by
  have hp := Nat.zero_lt_of_lt hb
  induction P using Polynomial.induction_on' with
  | add P Q ih jh => rw [mul_add,slice_add,slice_add,ih,jh]
  | monomial n a =>
    have e : (r+n)%q = (r+b)%q ↔ n%q = b := by
      have hh : (r+n)%q = (r+b)%q ↔ n%q = b%q :=
        ⟨Nat.ModEq.add_left_cancel' r,Nat.ModEq.add_left r⟩
      rwa [Nat.mod_eq_of_lt hb] at hh
    rw [← C_mul_X_pow_eq_monomial,mul_left_comm,← pow_add,slice_scale,slice_scale,
      slice_power hp,slice_power hp]
    simp only [e]

def Periodic (q r : ℕ) (P : K[X]) : Prop :=
  ∀ b < q, slice q ((r+b)%q) P = slice q b P

theorem period_divisor (hq : 0 < q) {r : ℕ} (hr : r ≤ q) (P : K[X]) :
    Periodic q r P ↔ X ^ q - 1 ∣ (X ^ r - 1) * P := by
  rw [← all_slices hq,sub_mul,one_mul]
  constructor
  · intro h t ht
    let b := ((q-r)+t)%q
    have hb : b < q := Nat.mod_lt _ hq
    have e : (r+b)%q = t := by
      unfold b
      rw [Nat.add_mod_mod,← add_assoc,Nat.add_sub_of_le hr,Nat.add_mod_left,Nat.mod_eq_of_lt ht]
    rw [slice_sub,← e,rotate _ _ hb,h b hb,sub_self]
  · intro h b hb
    have he := h ((r+b)%q) (Nat.mod_lt _ hq)
    rw [slice_sub,rotate _ _ hb,sub_eq_zero] at he
    exact he.symm

theorem period_threshold {p e : ℕ} [Fact p.Prime] [CharP K p]
    (hq : q = p ^ e) (a : ℕ) (ha : p ^ a ≤ q) (d : ℕ) {Q : K[X]} (h : Q.eval 1 ≠ 0) :
    Periodic q (p ^ a) ((X-1)^d * Q) ↔ q ≤ p ^ a + d := by
  subst q
  rw [period_divisor (pow_pos (Fact.out : Nat.Prime p).pos _) ha,
    ← at_one_power,← at_one_power,← mul_assoc,← pow_add,exact_order h]
end HassePolynomialMethod
