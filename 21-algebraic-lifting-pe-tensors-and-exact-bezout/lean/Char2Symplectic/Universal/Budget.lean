import Char2Symplectic.Universal.PointCount

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Universal.Frequency

variable {K : Type} [Field K] [Fintype K] {n m k C : ℕ}

def cost (k C : ℕ) := (2*k+1) * ((2*k+1) * (C * 2^(2*k)))

theorem budgetBound [CharP K 2] (pc : PointCount K (2*k) C) (hn : 0 < n)
    (hs : n + m ≤ 2*k) (A : Pencil K n m) :
    budget A ≤ cost k C * Fintype.card K ^ (2*(n+m)-1) := by
  let q := Fintype.card K
  let R := C * 2^(2*k) * q ^ (2*(n+m)-1)
  calc
    budget A ≤ ∑ _d : Fin (n+1), ∑ _r : Fin (n+1), R := by
      refine Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun r _ => ?_
      split
      next h =>
        have he : (2*d.val+r.val+1) + (2*m + 2*(n-1-d.val)-r.val) = 2*(n+m)-1 := by omega
        have hm : 2^m ≤ (2:ℕ)^(2*k) := Nat.pow_le_pow_right (by decide) (by omega)
        refine le_trans (Nat.mul_le_mul (pc hn hs A d r h)
          (Nat.mul_le_mul_right _ hm)) ?_
        unfold R q
        rw [← he, pow_add]
        exact le_of_eq (by ring)
      next => exact Nat.zero_le _
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have h : n+1 ≤ 2*k+1 := by omega
      exact (Nat.mul_le_mul h (Nat.mul_le_mul h (le_refl R))).trans
        (le_of_eq (by unfold cost R q; ring))

def cutoff (k C : ℕ) := 2^(2*k+1) * (2^(k+1))^2 * cost k C

theorem incompatible {P s T : ℕ} (hp : 2 ≤ P) (hc : cutoff k C < P)
    (hs : s ≤ k) (hs0 : 0 < s)
    (lo : (P - 1) ^ (2*k+1) ≤ (2^(k+1))^2 * P^(2*(k-s)) * T)
    (hi : T * P^(2*s) ≤ cost k C * P^(2*(2*s)-1)) : False := by
  have hpow : P^(2*k+1) ≤ 2^(2*k+1)*(P-1)^(2*k+1) := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  have he : 2*k+1+2*s = (2*(k-s)+(2*(2*s)-1)) + 2 := by omega
  have h : P^(2*k+1+2*s) ≤ cutoff k C * P^(2*(k-s)+(2*(2*s)-1)) := by
    rw [pow_add]
    refine le_trans (Nat.mul_le_mul_right _ (hpow.trans (Nat.mul_le_mul_left _ lo))) ?_
    calc
      _ = (2^(2*k+1)*(2^(k+1))^2 * P^(2*(k-s))) * (T * P^(2*s)) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ hi).trans (le_of_eq (by
        rw [pow_add P (2*(k-s))]
        unfold cutoff
        ring))
  rw [he, pow_add _ _ 2, mul_comm _ (P^2)] at h
  have h2 := le_of_mul_le_mul_right h (pow_pos (show 0 < P by omega) _)
  exact (not_lt.mpr h2) (hc.trans_le (by nlinarith only [hp]))

#print axioms budgetBound
#print axioms incompatible
end Char2Symplectic.Universal.Frequency
