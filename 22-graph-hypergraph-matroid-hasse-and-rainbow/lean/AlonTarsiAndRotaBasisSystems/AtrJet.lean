import AlonTarsiAndRotaBasisSystems.AtrDriskoWall
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Atr.Jet

variable {X : Type*} [Fintype X] {n p : ℕ}

/-- Integral Fermat quotient, also defined on multiples of the prime. -/
def delta (p : ℕ) (x : ℤ) : ℤ := (x ^ p - x) / p

theorem delta_spec (hp : Nat.Prime p) (x : ℤ) :
    (p : ℤ) * delta p x = x ^ p - x := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  apply Int.mul_ediv_cancel'
  rw [← CharP.intCast_eq_zero_iff (ZMod p) p, Int.cast_sub, Int.cast_pow, ZMod.pow_card, sub_self]

def moment (w x : X → ℤ) (d : ℕ) : ℤ := ∑ b, w b * x b ^ d

def silent (w x : X → ℤ) (n : ℕ) := ∀ d < n, moment w x d = 0

def shift (w x : X → ℤ) (r : ℕ) := fun b => w b * x b ^ r

/-- A mixed moment with k quotients costs exactly k divisions. All correction
terms below the threshold vanish before division in the integers. -/
theorem reduce (hp : Nat.Prime p) {w x : X → ℤ} (hw : silent w x n)
    (k r : ℕ) (h : r + k * p ≤ n) :
    (p : ℤ) ^ k * moment (shift w x r) (delta p ∘ x) k = moment w x (r + k * p) := by
  induction k generalizing r with
  | zero => simp [moment, shift]
  | succ k ih =>
    rw [Nat.succ_mul] at h
    have h1 : r + 1 + k * p < n := by have := hp.one_lt; omega
    have h2 : r + p + k * p ≤ n := by omega
    calc
      _ = (p : ℤ) ^ k * moment (shift w x (r+p)) (delta p ∘ x) k -
          (p : ℤ) ^ k * moment (shift w x (r+1)) (delta p ∘ x) k := by
        simp only [moment, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [shift, Function.comp_apply, pow_add, pow_one]
        have hd := delta_spec hp (x b)
        linear_combination (p : ℤ)^k * w b * x b ^ r * delta p (x b) ^ k * hd
      _ = _ := by
        rw [ih _ h2, ih _ h1.le, hw _ h1, sub_zero, Nat.succ_mul,
          show r + p + k * p = r + (k * p + p) by omega]

theorem lower (hp : Nat.Prime p) {w x : X → ℤ} (hw : silent w x n)
    {k r : ℕ} (h : r + k * p ≤ n) :
    silent (shift w x r) (delta p ∘ x) k := by
  intro d hd
  have hl : r + d * p < n :=
    lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hd hp.pos) _) h
  exact (mul_eq_zero.mp ((reduce hp hw d r hl.le).trans (hw _ hl))).resolve_left
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))

def depth (p n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => n / p + depth p (n / p) j

def digit (p : ℕ) (w x : X → ℤ) (n : ℕ) : ℕ → ℤ
  | 0 => moment w x n
  | j+1 => digit p (shift w x (n % p)) (delta p ∘ x) (n / p) j

/-- The residual is an integer sum at every truncation depth. -/
theorem tower (hp : Nat.Prime p) (j : ℕ) {w x : X → ℤ} (hw : silent w x n) :
    moment w x n = (p : ℤ) ^ depth p n j * digit p w x n j := by
  induction j generalizing w x n with
  | zero => simp [depth, digit]
  | succ j ih =>
    have he : n % p + n / p * p = n := by rw [Nat.mul_comm, Nat.mod_add_div]
    have ha := reduce hp hw _ _ he.le
    rw [he] at ha
    rw [← ha, ih (lower hp hw he.le), depth, digit, pow_add, mul_assoc]

end Atr.Jet
