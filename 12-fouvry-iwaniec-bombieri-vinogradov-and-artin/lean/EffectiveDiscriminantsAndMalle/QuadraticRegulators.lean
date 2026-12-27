import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveDiscriminantsAndMalle.QuadraticRegulators

/-- The norm equation for (x + y √d) / 2 for an odd fundamental discriminant. -/
def normTest (d p x y : ℕ) : Bool :=
  decide (x % 2 = y % 2 ∧ (x ^ 2 + 4 * p = d * y ^ 2 ∨ x ^ 2 = d * y ^ 2 + 4 * p))

/-- Verify an explicit gap between adjacent squares for every smaller y. -/
def noEarlier (d X Y : ℕ) : Bool :=
  (List.range Y).all fun y =>
    let a := (X * y) / Y
    y == 0 || decide (a ^ 2 + 4 < d * y ^ 2 ∧ d * y ^ 2 + 4 < (a + 1) ^ 2)

/-- A residue check for the minimal polynomial of (1 + √d) / 2. -/
def localTest (d B : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  decide (d < 4 * (B + 1) ^ 2) && (List.range (B + 1)).all fun p =>
    !decide p.Prime ||
    (List.range p).all (fun z => z ^ 2 % p != (z + (d - 1) / 4) % p) ||
    L.any (fun w => normTest d p w.1 w.2)

def row (d X Y : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  decide (d % 4 = 1 ∧ 4 < d ∧ 0 < X ∧ 0 < Y ∧
    X % 2 = Y % 2 ∧ X ^ 2 + 4 = d * Y ^ 2) &&
    noEarlier d X Y && localTest d (X / Y / 2 + 1) L

theorem localSound {d B : ℕ} {L : List (ℕ × ℕ)}
    (hl : localTest d B L = true) (p : ℕ) (hp : p.Prime) (hb : 4 * p ^ 2 ≤ d)
    (hz : ∃ z < p, z ^ 2 % p = (z + (d - 1) / 4) % p) :
    ∃ x y : ℕ, x % 2 = y % 2 ∧ (x ^ 2 + 4 * p = d * y ^ 2 ∨ x ^ 2 = d * y ^ 2 + 4 * p) := by
  simp only [localTest, Bool.and_eq_true, decide_eq_true_eq] at hl
  have h : p < B + 1 := by
    by_contra! h
    have hm : 4 * (B + 1) ^ 2 ≤ 4 * p ^ 2 := by gcongr
    exact (not_lt_of_ge (hm.trans hb)) hl.1
  obtain ⟨z, hzp, hz⟩ := hz
  have hlocal := List.all_eq_true.mp hl.2 p (List.mem_range.mpr h)
  simp [hp, List.all_eq_true, List.any_eq_true, normTest] at hlocal
  rcases hlocal with he | ⟨x, y, _, hxy⟩
  · exact (he z hzp hz).elim
  · exact ⟨x, y, hxy⟩

theorem firstSolution {d X Y : ℕ}
    (heq : X ^ 2 + 4 = d * Y ^ 2) (he : noEarlier d X Y = true)
    (x y : ℕ) (hy : 0 < y) (hx : x ^ 2 + 4 = d * y ^ 2 ∨ x ^ 2 = d * y ^ 2 + 4) :
    X ≤ x ∧ Y ≤ y := by
  have hle : Y ≤ y := by
    by_contra! hh
    have hc := List.all_eq_true.mp he y (List.mem_range.mpr hh)
    simp [hy.ne'] at hc
    rcases le_or_gt x (X * y / Y) with h | h
    · have h₁ : x ^ 2 ≤ (X * y / Y) ^ 2 := by gcongr
      omega
    · have h₂ : (X * y / Y + 1) ^ 2 ≤ x ^ 2 := by
        gcongr
        omega
      omega
  refine ⟨?_, hle⟩
  have hm : d * Y ^ 2 ≤ d * y ^ 2 := by gcongr
  have hs : X ^ 2 ≤ x ^ 2 := by omega
  by_contra! h
  exact (not_lt_of_ge hs) (by gcongr)

noncomputable def unitValue (d x y : ℕ) : ℝ := (x + y * Real.sqrt d) / 2

theorem fundamentalMinimum {d X Y : ℕ} {L : List (ℕ × ℕ)} (h : row d X Y L = true) :
    1 < unitValue d X Y ∧
    ∀ x y : ℕ, 0 < y → (x ^ 2 + 4 = d * y ^ 2 ∨ x ^ 2 = d * y ^ 2 + 4) →
      unitValue d X Y ≤ unitValue d x y := by
  simp only [row, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨_, hd, _, hY, _, heq⟩, he⟩, _⟩ := h
  constructor
  · have hs : 2 < Real.sqrt d := Real.lt_sqrt_of_sq_lt (by norm_cast)
    have hY' : (1 : ℝ) ≤ Y := by exact_mod_cast hY
    unfold unitValue
    nlinarith only [hs, mul_le_mul_of_nonneg_right hY' (Real.sqrt_nonneg (d : ℝ)),
      Nat.cast_nonneg (α := ℝ) X]
  · intro x y hy hx
    obtain ⟨h₁, h₂⟩ := firstSolution heq he x y hy hx
    unfold unitValue
    gcongr

theorem primeDiscriminants :
    Nat.Prime 5 ∧ Nat.Prime 13 ∧ Nat.Prime 29 ∧ Nat.Prime 53 ∧ Nat.Prime 173 ∧
    Nat.Prime 293 ∧ Nat.Prime 461 ∧ Nat.Prime 941 ∧ Nat.Prime 1877 ∧ Nat.Prime 3533 := by
  norm_num

theorem realExamples :
    row 5 1 1 [] = true ∧ row 13 3 1 [] = true ∧ row 29 5 1 [] = true ∧
    row 53 7 1 [] = true ∧ row 173 13 1 [] = true ∧ row 293 17 1 [] = true ∧
    row 461 365 17 [(21, 1)] = true ∧ row 941 1135 37 [(31, 1)] = true ∧
    row 1877 1603 37 [(43, 1)] = true ∧
    row 3533 2437 41 [(59, 1), (238, 4)] = true := by
  decide +kernel

/-- P n says every integral ideal of norm n is principal. -/
theorem classOneCriterion {d X Y : ℕ} {L : List (ℕ × ℕ)} {h : ℕ}
    (hc : row d X Y L = true) (P : ℕ → Prop)
    (smallIdeal : h ≠ 1 → ∃ n : ℕ, 0 < n ∧ 4 * n ^ 2 ≤ d ∧ ¬ P n)
    (factor : ∀ n : ℕ, 0 < n → ¬ P n → ∃ p ≤ n, p.Prime ∧ ¬ P p)
    (root : ∀ p : ℕ, p.Prime → ¬ P p → ∃ z < p, z ^ 2 % p = (z + (d - 1) / 4) % p)
    (conjugate : ∀ p : ℕ, p.Prime → ∀ x y : ℕ, x % 2 = y % 2 →
      (x ^ 2 + 4 * p = d * y ^ 2 ∨ x ^ 2 = d * y ^ 2 + 4 * p) → P p) :
    h = 1 := by
  by_contra hn
  obtain ⟨n, hn', hb, hnp⟩ := smallIdeal hn
  obtain ⟨p, hpn, hp, hf⟩ := factor n hn' hnp
  have hb' : 4 * p ^ 2 ≤ d := (show 4 * p ^ 2 ≤ 4 * n ^ 2 by gcongr).trans hb
  simp only [row, Bool.and_eq_true] at hc
  obtain ⟨x, y, he, hw⟩ := localSound hc.2 p hp hb' (root p hp hf)
  exact hf (conjugate p hp x y he hw)

/-- This tends past any fixed regulator cap even without a minimality test. -/
theorem regulatorGrowth (T : ℝ) {d x y : ℕ} (hy : 0 < y)
    (hd : (2 * Real.exp T) ^ 2 < d) :
    T < Real.log (unitValue d x y) := by
  have hs := Real.lt_sqrt_of_sq_lt hd
  have hy' : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have h : Real.exp T < unitValue d x y := by
    unfold unitValue
    linarith only [hs, mul_le_mul_of_nonneg_right hy' (Real.sqrt_nonneg (d : ℝ)),
      Nat.cast_nonneg (α := ℝ) x]
  exact (Real.lt_log_iff_exp_lt ((Real.exp_pos T).trans h)).mpr h

/-- The unit must generate. Taking a power preserves the product in the formula. -/
theorem powerAmbiguity (h : ℕ) (ε d L : ℝ)
    (hf : 2 * h * Real.log ε = Real.sqrt d * L) :
    2 * (1 : ℝ) * Real.log (ε ^ h) = Real.sqrt d * L := by
  rw [Real.log_pow, ← hf]
  ring

/-- Even membership in a multiplicative set of actual units survives the
substitution. The missing condition is that the new element generate. -/
theorem keepUnitAndValue (U : Set ℝ) (h : ℕ) (ε d L : ℝ)
    (hU : ∀ u ∈ U, ∀ k : ℕ, u ^ k ∈ U)
    (hu : ε ∈ U) (hone : 1 < ε) (hh : 1 < h)
    (hf : 2 * h * Real.log ε = Real.sqrt d * L) :
    ∃ η ∈ U, ε < η ∧ 2 * (1 : ℝ) * Real.log η = Real.sqrt d * L := by
  refine ⟨ε ^ h, hU ε hu h, ?_, powerAmbiguity h ε d L hf⟩
  simpa using pow_lt_pow_right₀ hone hh


/-- In Q(√10) the prime over 2 cannot be principal, yet an element
of norm 6 relates it to the primes over 3. -/
theorem ambiguityExample :
    (∀ a : Fin 5, (a.val ^ 2) % 5 ≠ 2 ∧ (a.val ^ 2) % 5 ≠ 3) ∧
    (3 : ℤ) ^ 2 - 10 = -1 ∧ (4 : ℤ) ^ 2 - 10 = 6 ∧
    (3 : ℤ) ^ 2 + 10 = 19 ∧ (19 : ℤ) ^ 2 - 10 * 6 ^ 2 = 1 := by
  decide +kernel

/-- The product identity gives a lower bound on the class number if
the regulator is sufficiently small. -/
theorem scalarThreshold (h : ℕ) (ε d L H : ℝ)
    (hf : 2 * h * Real.log ε = Real.sqrt d * L)
    (he : 1 < ε) (hL : 2 * H * Real.log ε < Real.sqrt d * L) :
    H < h := by
  apply lt_of_mul_lt_mul_right _ (Real.log_pos he).le
  linarith only [hf, hL]

/-- A scalar countermodel, with L = 1 and h = 1. No unit equation is imposed. -/
theorem noScalarCeiling (B : ℕ) :
    ∃ p d : ℕ, B < d ∧ p.Prime ∧ ((p % 4 = 1 ∧ d = p) ∨ (p % 4 = 3 ∧ d = 4 * p)) ∧
      ∃ ε : ℝ, 1 < ε ∧ Real.log (Real.sqrt d / 2) < Real.log ε ∧
      2 * (1 : ℝ) * Real.log ε = Real.sqrt d * 1 := by
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + 5)
  have hodd := hp.eq_two_or_odd
  let d := if p % 4 = 1 then p else 4 * p
  have hd : B < d := by unfold d; split <;> omega
  have hpos : 0 < (d : ℝ) := by exact_mod_cast (Nat.zero_le B).trans_lt hd
  refine ⟨p, d, hd, hp, ?_, Real.exp (Real.sqrt d / 2), ?_, ?_, ?_⟩
  · unfold d
    split <;> omega
  · exact Real.one_lt_exp_iff.mpr (by positivity)
  · rw [Real.log_exp]
    linarith only [Real.log_le_sub_one_of_pos (show 0 < Real.sqrt d / 2 by positivity)]
  · rw [Real.log_exp]
    ring

end EffectiveDiscriminantsAndMalle.QuadraticRegulators

#print axioms EffectiveDiscriminantsAndMalle.QuadraticRegulators.localSound
#print axioms EffectiveDiscriminantsAndMalle.QuadraticRegulators.firstSolution
#print axioms EffectiveDiscriminantsAndMalle.QuadraticRegulators.fundamentalMinimum
#print axioms EffectiveDiscriminantsAndMalle.QuadraticRegulators.primeDiscriminants
#print axioms EffectiveDiscriminantsAndMalle.QuadraticRegulators.realExamples
#print axioms EffectiveDiscriminantsAndMalle.QuadraticRegulators.classOneCriterion
#print axioms EffectiveDiscriminantsAndMalle.QuadraticRegulators.regulatorGrowth
#print axioms EffectiveDiscriminantsAndMalle.QuadraticRegulators.powerAmbiguity
#print axioms EffectiveDiscriminantsAndMalle.QuadraticRegulators.keepUnitAndValue
#print axioms EffectiveDiscriminantsAndMalle.QuadraticRegulators.ambiguityExample
#print axioms EffectiveDiscriminantsAndMalle.QuadraticRegulators.scalarThreshold
#print axioms EffectiveDiscriminantsAndMalle.QuadraticRegulators.noScalarCeiling
#print axioms EffectiveDiscriminantsAndMalle.QuadraticRegulators.normTest
#print axioms EffectiveDiscriminantsAndMalle.QuadraticRegulators.noEarlier
#print axioms EffectiveDiscriminantsAndMalle.QuadraticRegulators.localTest
#print axioms EffectiveDiscriminantsAndMalle.QuadraticRegulators.row
#print axioms EffectiveDiscriminantsAndMalle.QuadraticRegulators.unitValue
