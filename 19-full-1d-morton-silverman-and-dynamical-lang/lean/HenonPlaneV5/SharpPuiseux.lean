import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace CriticalDiscBudget

/-- The conjugate discs are disjoint and have equal root counts. -/
theorem rotationCutoff {k m d : ℕ} (hk : 2 ≤ k)
    (hr : (k-1)*m ≤ d-1) : k*m ≤ 2*(d-1) := by
  calc
    k*m ≤ (2*(k-1))*m := Nat.mul_le_mul_right _ (by omega)
    _ = 2*((k-1)*m) := Nat.mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul_left 2 hr

/-- Collapse an arbitrary tail of unramified terms. -/
theorem collapseTail {d m k : ℕ} {x : ℕ → ℚ}
    (first : ∃ c : ℤ, (m:ℚ)*(d*x 1-k*x 0) = c)
    (tail : ∀ i : ℕ, 0 < i → ∃ c : ℤ, (m:ℚ)*(d:ℚ)^i*(d*x (i+1)-x i) = c)
    (n : ℕ) : ∃ c : ℤ, (m:ℚ)*((d:ℚ)^(n+1)*x (n+1)-k*x 0) = c := by
  induction n with
  | zero => simpa using first
  | succ n ih =>
    obtain ⟨c,hc⟩ := ih
    obtain ⟨b,hb⟩ := tail (n+1) (by omega)
    refine ⟨c+b, ?_⟩
    rw [Int.cast_add, ← hc, ← hb, pow_succ _ (n+1)]
    ring

/-- Charge according to actual loss rather than counting all contractions. -/
theorem charge {x ρ : ℚ} {u : ℕ → ℚ} {w : ℕ → ℕ}
    (hr : 0 < ρ) (first : u 0 ≤ x)
    (step : ∀ i, u (i+1) ≤ ρ^(w i)*u i) :
    ∀ n, u n ≤ ρ^(Nat.rec (motive := fun _ => ℕ) 0 (fun i r => r + w i) n)*x := by
  intro n
  induction n with
  | zero => simpa using first
  | succ n ih =>
    have hu := mul_le_mul_of_nonneg_left ih (pow_nonneg hr.le (w n))
    refine (step n).trans (hu.trans ?_)
    change _ ≤ ρ^(Nat.rec (motive := fun _ => ℕ) 0 (fun i r => r + w i) n + w n)*x
    rw [pow_add]
    exact le_of_eq (by ring)

/-- In degree six one nontrivial payment is due only at k = 4. -/
theorem sexticBudget {n m j : ℕ} (h : m + 3*j ≤ 10)
    (hz : n ≤ j) (hj : 1 ≤ j) :
    j ≤ 3 ∧ n ≤ 3 ∧ n+m+j ≤ 9 := by
  omega

/-- A step strictly across the fixed point is at least a lattice step. -/
theorem crossingGap {q r u b d k m : ℚ} (he : d*r = k*q + b)
    (h : r ≤ u) (hu : u < q) (hd : 0 < d) (hk : 0 < k)
    (hlt : k < d) (hm : 0 < m)
    (hi : ∃ a : ℤ, m*((d-k)*u-b) = a) :
    1 < m*(d*(q-r)) := by
  obtain ⟨a,ha⟩ := hi
  have hp : 0 < (d-k)*u-b := by
    nlinarith [mul_pos hk (sub_pos.mpr hu), mul_le_mul_of_nonneg_left h hd.le]
  have hp' : 0 < (a : ℚ) := ha ▸ mul_pos hm hp
  have hpz : 0 < a := by exact_mod_cast hp'
  have ha1 : 1 ≤ (a : ℚ) := by exact_mod_cast (show (1:ℤ) ≤ a by omega)
  have hq : (d-k)*u-b < d*(q-r) := by
    nlinarith [mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hu)]
  rw [← ha] at ha1
  exact ha1.trans_lt (mul_lt_mul_of_pos_left hq hm)

theorem finalGap {q r u x d k m : ℚ} (he : d*r = k*q+(d-k)*u)
    (h : x ≤ q) (hk : k < d) (hm : 0 < m)
    (hg : 1 ≤ m*((d-k)*(x-u))) :
    1 ≤ m*(d*(q-r)) := by
  apply hg.trans
  apply mul_le_mul_of_nonneg_left _ hm.le
  nlinarith [mul_le_mul_of_nonneg_left h (sub_pos.mpr hk).le]

theorem sexticEndpoint :
    (3:ℕ)^14 ≤ 400*2^14 ∧ 400*2^15 < (3:ℕ)^15 := by
  decide +kernel

#print axioms rotationCutoff
#print axioms collapseTail
#print axioms charge
#print axioms sexticBudget
#print axioms crossingGap
#print axioms finalGap
#print axioms sexticEndpoint
end CriticalDiscBudget
