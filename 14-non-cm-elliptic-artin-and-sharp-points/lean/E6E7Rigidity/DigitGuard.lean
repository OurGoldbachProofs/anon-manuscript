import PackedIntervals
import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 1500000

namespace DigitGuard
open PackedIntervals Finset

def bias : ℕ := 2^2687

theorem radixEq : radix = 2*bias := by decide +kernel

theorem offset (n : ℕ) : flags n = ∑ i ∈ range n, bias * radix^i := by
  have e : (radix^n - 1) / (radix - 1) = ∑ i ∈ range n, radix^i := by
    have h : (∑ i ∈ range n, radix^i) * (radix-1) = radix^n-1 :=
      geom_sum_mul_of_one_le (by decide +kernel) n
    rw [← h,Nat.mul_div_cancel _ (by decide +kernel : 0 < radix-1)]
  unfold flags
  rw [e,sum_mul]
  exact sum_congr rfl fun i _ => by rw [mul_comm]; rfl

def word (n : ℕ) (d : ℕ → ℕ) := ∑ i ∈ range n, d i * radix^i

theorem cons (n : ℕ) (d : ℕ → ℕ) :
    word (n+1) d = d 0 + radix*word n (fun i => d (i+1)) := by
  unfold word
  rw [sum_range_succ',pow_zero,mul_one,add_comm,mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem get (n : ℕ) (d : ℕ → ℕ) (h : ∀ i < n, d i < radix) (i : ℕ) (hi : i < n) :
    (word n d).testBit (2688*i+2687) = (d i).testBit 2687 := by
  induction n generalizing i d with
  | zero => omega
  | succ n ih =>
    rw [cons]
    have h0 := h 0 (by omega)
    cases i with
    | zero =>
      rw [Nat.mul_zero,Nat.zero_add,Nat.testBit_eq_decide_div_mod_eq,
        Nat.testBit_eq_decide_div_mod_eq,radixEq,show 2*bias * word n (fun i => d (i+1)) =
          2^2687*(2*word n (fun i => d (i+1))) by unfold bias; ring,
        Nat.add_mul_div_left _ _ (by positivity),Nat.add_mul_mod_self_left]
    | succ i =>
      rw [show 2688*(i+1)+2687 = 2688+(2688*i+2687) by omega,
        ← Nat.testBit_shiftRight,Nat.shiftRight_eq_div_pow]
      change ((d 0 + radix*_) / radix).testBit _ = _
      rw [Nat.add_mul_div_left _ _ (by decide +kernel : 0 < radix),Nat.div_eq_of_lt h0,zero_add]
      exact ih _ (fun j hj => h _ (by omega)) i (by omega)

theorem sign (n : ℕ) (f : ℕ → ℤ)
    (hb : ∀ i < n, |f i| < (bias:ℤ))
    (h : ((∑ i ∈ range n, f i * (radix:ℤ)^i) + (flags n:ℤ)).toNat &&& flags n = flags n)
    (i : ℕ) (hi : i < n) : 0 ≤ f i := by
  let d := fun j => (f j + ↑bias).toNat
  have hl (j : ℕ) (hj : j < n) : 0 ≤ f j + ↑bias := by
    linarith [(abs_lt.mp (hb j hj)).1]
  have hu (j : ℕ) (hj : j < n) : d j < radix := by
    have hx0 : 0 < bias := by decide +kernel
    have hx := (abs_lt.mp (hb j hj)).2
    rw [radixEq]
    unfold d
    omega
  have eq : ((∑ j ∈ range n, f j * (radix:ℤ)^j) + (flags n:ℤ)).toNat = word n d := by
    rw [offset]
    push_cast
    rw [← sum_add_distrib,← Int.toNat_natCast (word n d)]
    congr 1
    unfold word
    push_cast
    refine sum_congr rfl fun j hj => ?_
    rw [← add_mul]
    unfold d
    rw [Int.toNat_of_nonneg (hl j (mem_range.mp hj))]
  rw [eq,offset] at h
  have g := congrArg (fun z : ℕ => z.testBit (2688*i+2687)) h
  change (word n d &&& word n (fun _ => bias)).testBit _ = (word n (fun _ => bias)).testBit _ at g
  rw [Nat.testBit_and,get n d hu i hi,get n (fun _ => bias) (by intro _ _; decide +kernel) i hi] at g
  have hf : (bias.testBit 2687) = true := by decide +kernel
  rw [hf,Bool.and_true] at g
  by_contra! he
  have hm : d i < 2^2687 := by
    change d i < bias
    have := hl i hi
    unfold d
    omega
  rw [Nat.testBit_lt_two_pow hm] at g
  contradiction
end DigitGuard

#print axioms DigitGuard.radixEq
#print axioms DigitGuard.offset
#print axioms DigitGuard.cons
#print axioms DigitGuard.get
#print axioms DigitGuard.sign
