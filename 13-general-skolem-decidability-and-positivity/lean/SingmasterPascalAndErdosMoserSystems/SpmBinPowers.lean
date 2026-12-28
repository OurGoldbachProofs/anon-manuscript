module

public import SingmasterPascalAndErdosMoserSystems.SpmBinChain

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

/-- A division-free comparison, including the endpoint n = a k. -/
theorem pow_le_entry {a n k : ℕ} (ha : 1 ≤ a) (h : a * k ≤ n) :
    a ^ k ≤ n.choose k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ] at h
    obtain _ | n := n
    · omega
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
    rw [← Nat.add_one_mul_choose_eq, pow_succ, mul_assoc, mul_comm (a ^ k)]
    exact Nat.mul_le_mul (by rwa [Nat.mul_succ]) (ih (by omega))

theorem left_log {t : ℕ} (ht : 1 < t) {x : ℕ × ℕ} (hx : x ∈ leftFiber t) :
    x.2 ≤ Nat.log 2 t := by
  obtain ⟨h,l⟩ := (mem_leftFiber ht).mp hx
  exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : t ≠ 0)).mpr
    ((pow_le_entry (by decide) l).trans_eq h)

theorem left_card_log {t : ℕ} (ht : 1 < t) : (leftFiber t).card ≤ Nat.log 2 t := by
  rw [← Finset.card_range (Nat.log 2 t)]
  apply Finset.card_le_card_of_injOn (fun x => x.2 - 1)
  · intro x hx
    have := left_bounds ht hx
    have := left_log ht hx
    exact Finset.mem_range.mpr (show x.2 - 1 < Nat.log 2 t by omega)
  · intro x hx y hy h
    have := left_bounds ht hx
    have := left_bounds ht hy
    exact same_column ht hx hy (by dsimp at h; omega)

theorem row_window {t b : ℕ} (ht : 1 < t) {x : ℕ × ℕ} (hx : x ∈ leftFiber t)
    (h : Nat.log 2 t < b * x.2) : x.1 < 2 ^ b * x.2 := by
  by_contra! e
  have z := pow_le_entry (show 1 ≤ (2 : ℕ) ^ b from Nat.two_pow_pos b) e
  rw [← pow_mul, ((mem_leftFiber ht).mp hx).1] at z
  exact h.not_ge ((Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : t ≠ 0)).mpr z)

end Spm
