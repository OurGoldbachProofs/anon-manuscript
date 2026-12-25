import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GSpOrbits
open Finset

-- The subspace recurrence, by intersecting with a hyperplane (dual convention).
def gauss (q : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | d+1, j+1 => gauss q d j + q^(j+1) * gauss q d (j+1)

theorem edge (q d : ℕ) : gauss q d 0 = 1 := by cases d <;> rfl

theorem vanish (q d j : ℕ) (h : d < j) : gauss q d j = 0 := by
  induction d generalizing j with
  | zero => cases j with
    | zero => omega
    | succ => rfl
  | succ d ih =>
    cases j with
    | zero => omega
    | succ j => simp [gauss, ih j (by omega), ih (j+1) (by omega)]

def w (q j : ℕ) : ℤ := (-1)^j * (q : ℤ)^(j.choose 2)

theorem step (q j : ℕ) : w q (j+1) = -w q j * (q : ℤ)^j := by
  simp only [w, Nat.choose_succ_succ, Nat.choose_one_right, pow_add, pow_one]
  ring

theorem inclusion (q d : ℕ) :
    ∑ j ∈ range d, (-1 : ℤ)^(j+2) * (q : ℤ)^((j+1).choose 2) *
      gauss q d (j+1) = if 1 ≤ d then 1 else 0 := by
  cases d with
  | zero => simp
  | succ d =>
    let f := fun i => w q i * (q : ℤ)^i * gauss q d i
    have term (j : ℕ) :
        (-1 : ℤ)^(j+2) * (q : ℤ)^((j+1).choose 2) * gauss q (d+1) (j+1) =
          f j - f (j+1) := by
      have a : (-1 : ℤ)^(j+2) * (q : ℤ)^((j+1).choose 2) = -w q (j+1) := by
        rw [w, pow_succ (-1 : ℤ) (j+1)]
        ring
      rw [a, gauss]
      dsimp [f]
      rw [step]
      ring
    simp_rw [term]
    rw [sum_range_sub']
    simp [f, w, edge, vanish q d (d+1) (by omega)]

theorem sandwich (q d : ℕ) :
    (if 1 ≤ d then 1 else 0 : ℝ) ≤ gauss q d 1 ∧
    (gauss q d 1 : ℝ) - (if 1 ≤ d then 1 else 0) ≤ (q : ℝ) * gauss q d 2 := by
  cases d with
  | zero => simp [gauss]
  | succ d =>
    rw [gauss, gauss, edge, ite_eq_left (by omega)]
    push_cast
    constructor
    · exact le_add_of_nonneg_right (by positivity)
    · rw [add_sub_cancel_left]
      gcongr <;> simp
      positivity

theorem defect {ι : Type} (s : Finset ι) (p : ι → ℝ) (d : ι → ℕ)
    (q r : ℕ) (o₂ gl₂ k δ : ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (h0 : ∑ i ∈ s, p i * (if 1 ≤ d i then 1 else 0) = δ)
    (h1 : ∑ i ∈ s, p i * gauss q (d i) 1 = 1/k)
    (h2 : ∑ i ∈ s, p i * gauss q (d i) 2 = o₂ / ((q : ℝ)^(2*r)*gl₂)) :
    0 ≤ 1/k - δ ∧ 1/k - δ ≤ q*o₂ / ((q : ℝ)^(2*r)*gl₂) := by
  rw [← h0, ← h1, mul_div_assoc, ← h2, mul_sum]
  constructor
  · exact sub_nonneg.mpr (sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (sandwich q (d i)).1 (hp i hi))
  · rw [← sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_sub, mul_left_comm (q : ℝ)]
    exact mul_le_mul_of_nonneg_left (sandwich q (d i)).2 (hp i hi)

theorem witt (s t : ℕ) (h : t ≤ s) :
    t*(s-t) + t.choose 2 ≤ s.choose 2 := by
  induction s, h using Nat.le_induction with
  | base => simp
  | succ s hs ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.succ_sub hs, Nat.mul_succ]
    linarith only [ih, hs]

theorem aut (s : ℕ) : s^2 = s + 2 * s.choose 2 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith only [ih]

-- Local q-adic exponents in the two weighted estimates, before divisor losses.
theorem weighted (s t r n : ℕ) (h : t ≤ s) :
    ((t*(s-t) + t.choose 2 : ℕ) : ℤ) + s.choose 2 - (s:ℤ)^2 - s*r ≤
        -((s:ℤ)*(r+1)) ∧
    ((t*(s-t) + t.choose 2 : ℕ) : ℤ) + (n:ℤ)*s - (s:ℤ)^2 ≤
        ((n:ℤ)-1)*s := by
  have ha : (s : ℤ)^2 = s + 2*(s.choose 2 : ℤ) := by exact_mod_cast aut s
  have hw : ((t*(s-t) + t.choose 2 : ℕ) : ℤ) ≤ s.choose 2 := by exact_mod_cast witt s t h
  constructor <;> linarith only [ha, hw, Int.natCast_nonneg (s.choose 2)]

end GSpOrbits

#print axioms GSpOrbits.edge
#print axioms GSpOrbits.vanish
#print axioms GSpOrbits.step
#print axioms GSpOrbits.inclusion
#print axioms GSpOrbits.sandwich
#print axioms GSpOrbits.defect
#print axioms GSpOrbits.witt
#print axioms GSpOrbits.aut
#print axioms GSpOrbits.weighted
