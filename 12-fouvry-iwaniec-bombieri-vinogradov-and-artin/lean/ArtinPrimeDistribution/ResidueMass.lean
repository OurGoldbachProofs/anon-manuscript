import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ArtinPrimeDistribution.ResidueMass

/-- A local unit has one forbidden point in a fibre of size b. -/
def keep (b : ℚ) (trigger : Bool) : ℚ :=
  if trigger then 1 - 1 / b else 1

theorem vanish {b : ℚ} (h : 1 ≤ b) (t : Bool) :
    keep b t = 0 ↔ t = true ∧ b = 1 := by
  have hb : b ≠ 0 := by linarith
  cases t
  · simp [keep]
  · simp only [keep, ↓reduceIte, true_and]
    rw [sub_eq_zero, eq_div_iff hb]
    simp

theorem survive {b : ℚ} (h : 1 < b) (t : Bool) : 0 < keep b t := by
  cases t
  · norm_num [keep]
  · simp only [keep, ↓reduceIte, sub_pos]
    exact (div_lt_iff₀ (by linarith : 0 < b)).mpr (by linarith)

/-- Orthogonality at a single quadratic constraint. -/
theorem sign_filter (x : ℚ) (hx : x = 1 ∨ x = -1) :
    (1 - x) / 2 = if x = -1 then 1 else 0 := by
  rcases hx with rfl | rfl <;> norm_num

/-- All quadratic tests must fail to generate in order to reject the group. -/
theorem joint_filter {ι : Type} (s : Finset ι) (x : ι → ℚ)
    (hx : ∀ i ∈ s, x i = 1 ∨ x i = -1) :
    1 - ∏ i ∈ s, ((1 + x i) / 2) = 0 ↔ ∀ i ∈ s, x i = 1 := by
  constructor
  · intro h i hi
    rcases hx i hi with e | e
    · exact e
    · have hz : ∏ j ∈ s, ((1 + x j) / 2) = 0 :=
        Finset.prod_eq_zero hi (by norm_num [e])
      rw [hz] at h
      norm_num at h
  · intro h
    rw [Finset.prod_eq_one (fun i hi => by norm_num [h i hi]), sub_self]

/-- Orthogonality of the zero and nonzero local masses. -/
theorem support {ι : Type} (s : Finset ι) (f : ι → ℚ)
    (h : ∀ a ∈ s, 0 ≤ f a) :
    0 < ∑ a ∈ s, f a ↔ ∃ a ∈ s, 0 < f a := by
  constructor
  · contrapose!
    intro he
    exact Finset.sum_nonpos he
  · rintro ⟨a, ha, hv⟩
    exact hv.trans_le (Finset.single_le_sum h ha)

/-- The unnormalised local divisor weight at a unit is p/(p-1). -/
def divisorMass (p u : ℚ) (mark : Bool) : ℚ :=
  1 - 1 / ((p - 1) * u) + keep u mark * p / (p - 1)^2

theorem twist_difference {p u : ℚ} (hp : 1 < p) (hu : 1 ≤ u) :
    divisorMass p u false - divisorMass p u true = p / (u * (p - 1)^2) := by
  have a : p - 1 ≠ 0 := by linarith
  have b : u ≠ 0 := by linarith
  simp only [divisorMass, keep, ↓reduceIte, Bool.false_eq_true]
  field_simp
  ring

theorem exceptional_cube :
    divisorMass 3 1 true = 1/2 ∧ divisorMass 3 1 false = 5/4 := by
  norm_num [divisorMass, keep]

/-- A local Artin support described by its two residues. -/
def two (a : ℕ) : Prop := a % 8 = 3 ∨ a % 8 = 5

theorem two_shift (a : ℕ) : two a ∧ two (a + 2) ↔ a % 8 = 3 := by
  unfold two
  omega

theorem two_sum (a b : ℕ) (ha : two a) (hb : two b) :
    (a + b) % 8 ≠ 4 := by
  unfold two at *
  omega

theorem two_triples (n : ℕ) (h : n % 2 = 1) :
    ∃ a b c : ℕ, two a ∧ two b ∧ two c ∧ (a + b + c) % 8 = n % 8 := by
  have hr : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  rcases hr with e|e|e|e
  · exact ⟨3, 3, 3, by simp [two, e]⟩
  · exact ⟨3, 3, 5, by simp [two, e]⟩
  · exact ⟨3, 5, 5, by simp [two, e]⟩
  · exact ⟨5, 5, 5, by simp [two, e]⟩

theorem forced_factor (p h : ℕ) (hp : p % 3 = 2) (hh : h % 3 = 1) :
    3 ∣ p + h := by omega

/-- Two conjugation-invariant distributions on the three classes of the cubic group. -/
theorem cubic_ambiguity :
    ∃ u v : Fin 3 → ℚ, (∀ i, 0 ≤ u i ∧ 0 ≤ v i) ∧
      u 0 + u 1 = v 0 + v 1 ∧ u 2 = v 2 ∧
      u 0 + u 1 + u 2 = 1 ∧ u 0 ≠ v 0 := by
  refine ⟨![1/2, 0, 1/2], ![0, 1/2, 1/2], ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · norm_num

end ArtinPrimeDistribution.ResidueMass
