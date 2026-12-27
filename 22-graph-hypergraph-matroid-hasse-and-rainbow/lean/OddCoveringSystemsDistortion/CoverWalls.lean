import Mathlib
import OddCoveringSystemsDistortion.CoverWallAffine

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddCoveringSystemsDistortion

def realTail (p : ℕ) (g : ℕ → ℝ) (h : ℕ) : ℝ :=
  ((p-1 : ℕ) : ℝ) * ((p : ℝ)^3 * g (2*h) + (p : ℝ)^2 * g (3*h) +
    p * g (4*h) + g (5*h)) + g (6*h)

/-- The exact independent comparison cost, expressed in millionths.
The control is c = 1/(1-δ). No clipping of the state occurs in this definition. -/
noncomputable def independentCost (c : ℕ → ℕ → ℝ) : List ℕ → ℕ → ℝ
  | [], _ => 0
  | p :: ps, h =>
    let f := independentCost c ps
    let d := (p : ℝ)^5
    (max 0 (d + c p h * (fiveLoad p h - d)) * 1000000 +
      (d - c p h * (p : ℝ)^4) * f h + c p h * realTail p f h) / d

theorem capped_index (v : List ℕ) (k h : ℕ) (hk : 1 ≤ k) :
    wallAt v (k * min h 64) = wallAt v (k * h) := by
  rcases le_total h 64 with h' | h'
  · rw [min_eq_left h']
  · rw [min_eq_right h']
    have hm : 64 ≤ k * 64 := by omega
    have hn := hm.trans (Nat.mul_le_mul_left k h')
    unfold wallAt
    rw [min_eq_right hm, min_eq_right hn]

theorem capped_tail (p h : ℕ) (v : List ℕ) :
    fiveTail p (wallAt v) (min h 64) = fiveTail p (wallAt v) h := by
  unfold fiveTail
  rw [capped_index v 2 h (by decide), capped_index v 3 h (by decide),
      capped_index v 4 h (by decide), capped_index v 5 h (by decide),
      capped_index v 6 h (by decide)]

theorem realTail_mono (p h : ℕ) (v : List ℕ) (g : ℕ → ℝ) (hh : ∀ i, (wallAt v i : ℝ) ≤ g i) :
    (fiveTail p (wallAt v) h : ℝ) ≤ realTail p g h := by
  unfold fiveTail realTail
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  gcongr <;> apply hh

theorem independent_lower (c : ℕ → ℕ → ℝ) (hc : ∀ p h, 1 ≤ c p h ∧ c p h ≤ 2)
    (ps : List ℕ) (hp : ∀ p ∈ ps, 3 ≤ p) (h : ℕ) :
    (wallAt (wallTable ps) h : ℝ) ≤ independentCost c ps h := by
  induction ps generalizing h with
  | nil => simp [wallAt, wallTable, independentCost]
  | cons p ps ih =>
    have ih' := ih (fun q hq => hp q (List.mem_cons_of_mem p hq))
    have pp := hp p List.mem_cons_self
    have hp0 : 0 < p := by omega
    have hd : 2 * p^4 ≤ p^5 := by
      rw [pow_succ p 4, mul_comm (p^4) p]
      exact Nat.mul_le_mul_right _ (by omega)
    have h₁ := hc p h
    have hc0 : 0 ≤ c p h := zero_le_one.trans h₁.1
    have h₂ : 0 ≤ (p : ℝ)^5 - c p h * (p : ℝ)^4 := by
      apply sub_nonneg.mpr
      exact (mul_le_mul_of_nonneg_right h₁.2 (by positivity : (0 : ℝ) ≤ p^4)).trans
        (by exact_mod_cast hd)
    have ha : (fiveLoad p (min h 64) : ℝ) ≤ fiveLoad p h :=
      Nat.cast_le.mpr (Nat.mul_le_mul_right _ (min_le_left h 64))
    rw [wallAt_step, wallCell, capped_tail, independentCost]
    rw [le_div_iff₀ (by positivity : 0 < (p : ℝ)^5), mul_comm]
    have W := wall_floor (p^5) (p^4) (fiveLoad p (min h 64))
      (wallAt (wallTable ps) (min h 64)) (fiveTail p (wallAt (wallTable ps)) h)
      (c p h) (by positivity) hd h₁.1 h₁.2
    simp only [Nat.cast_pow] at W
    apply W.trans
    have he : wallAt (wallTable ps) (min h 64) = wallAt (wallTable ps) h := by
      simp [wallAt]
    rw [he]
    refine add_le_add (add_le_add ?_ (mul_le_mul_of_nonneg_left (ih' h) h₂))
      (mul_le_mul_of_nonneg_left (realTail_mono p h _ _ ih') hc0)
    gcongr

theorem independent_wall (c : ℕ → ℕ → ℝ) (hc : ∀ p h, 1 ≤ c p h ∧ c p h ≤ 2) :
    1053999 / 1000000 ≤ independentCost c smallOddPrimes 1 / 1000000 := by
  have h := independent_lower c hc smallOddPrimes (fun p hp => (wall_primes p hp).1) 1
  rw [wall_number, Nat.cast_ofNat] at h
  exact div_le_div_of_nonneg_right h (by norm_num)

theorem normal_controls (d : ℕ → ℕ → ℝ) (hd : ∀ p h, 0 ≤ d p h ∧ d p h ≤ 1/2) :
    ∀ p h, 1 ≤ 1 / (1 - d p h) ∧ 1 / (1 - d p h) ≤ 2 := by
  intro p h
  obtain ⟨h₁,h₂⟩ := hd p h
  have ht : 0 < 1 - d p h := by linarith
  rw [le_div_iff₀ ht, div_le_iff₀ ht]
  constructor <;> linarith

theorem threshold_wall (d : ℕ → ℕ → ℝ) (hd : ∀ p h, 0 ≤ d p h ∧ d p h ≤ 1/2) :
    1053999 / 1000000 ≤ independentCost (fun p h => 1 / (1 - d p h)) smallOddPrimes 1 / 1000000 :=
  independent_wall (fun p h => 1 / (1 - d p h)) (normal_controls d hd)

end OddCoveringSystemsDistortion

#print axioms OddCoveringSystemsDistortion.capped_index
#print axioms OddCoveringSystemsDistortion.capped_tail
#print axioms OddCoveringSystemsDistortion.realTail_mono
#print axioms OddCoveringSystemsDistortion.independent_lower
#print axioms OddCoveringSystemsDistortion.independent_wall
#print axioms OddCoveringSystemsDistortion.normal_controls
#print axioms OddCoveringSystemsDistortion.threshold_wall
