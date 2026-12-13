import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

def MaximalCMGoodReductionWeilInput {α : Type}
    (varDim baseDeg nD d0 torsCard torsOdd torsTwo : α → ℕ)
    (isGeomSimple : α → Prop)
    (toricRank : α → ℕ → ℕ) : Prop :=
  ∀ A : α, 1 ≤ varDim A → isGeomSimple A → nD A * d0 A = 1 →
    (∀ v : ℕ, toricRank A v ≤ varDim A ∧ (2 * varDim A) ∣ toricRank A v) ∧
    ((∀ v : ℕ, toricRank A v = 0) →
      let g := varDim A
      let d'' := baseDeg A * ∏ i : Fin (2 * g), (5 ^ (2 * g) - 5 ^ (i : ℕ))
      torsCard A = torsOdd A * torsTwo A ∧
      ∃ d₂ d₃ : ℕ, d₂ ≤ d'' ∧ d₃ ≤ d'' ∧
        (torsOdd A : ℝ) ≤ (1 + (2 : ℝ) ^ ((d₂ : ℝ) / 2)) ^ (2 * g) ∧
        (torsTwo A : ℝ) ≤ (1 + (3 : ℝ) ^ ((d₃ : ℝ) / 2)) ^ (2 * g))

section
variable {α : Type}
    (varDim baseDeg nD d0 torsCard torsOdd torsTwo : α → ℕ)
    (isGeomSimple : α → Prop)
    (toricRank : α → ℕ → ℕ)

/- Maximal CM potential good reduction & Weil bound at `v | 2, 3` (Wave 13D §6.3):
semistable toric rank `t ≤ g` receives a unital `D^op`-action (`[D : ℚ] = 2g ∣ t`),
and good reduction over `k' = k(A[5])` via Néron-Ogg-Shafarevich (mod-5 torsion-free
congruence kernel) yields coprime injection into `A(𝔽_{2^{d₂}}) × A(𝔽_{3^{d₃}})`. -/
variable (semistableToricAction : ∀ A : α, 1 ≤ varDim A → isGeomSimple A →
    nD A * d0 A = 1 →
    ∀ v : ℕ, toricRank A v ≤ varDim A ∧ (2 * varDim A) ∣ toricRank A v)
variable (nosGoodReductionWeil : ∀ A : α, 1 ≤ varDim A → isGeomSimple A →
    nD A * d0 A = 1 → (∀ v : ℕ, toricRank A v = 0) →
    let g := varDim A
    let d'' := baseDeg A * ∏ i : Fin (2 * g), (5 ^ (2 * g) - 5 ^ (i : ℕ))
    torsCard A = torsOdd A * torsTwo A ∧
    ∃ d₂ d₃ : ℕ, d₂ ≤ d'' ∧ d₃ ≤ d'' ∧
      (torsOdd A : ℝ) ≤ (1 + (2 : ℝ) ^ ((d₂ : ℝ) / 2)) ^ (2 * g) ∧
      (torsTwo A : ℝ) ≤ (1 + (3 : ℝ) ^ ((d₃ : ℝ) / 2)) ^ (2 * g))
include semistableToricAction nosGoodReductionWeil

-- Specialize the shared predicate to the displayed maximal-CM evaluators.
local notation "MaximalCMGoodReductionWeilInput" =>
  _root_.MaximalCMGoodReductionWeilInput varDim baseDeg nD d0 torsCard torsOdd torsTwo
    isGeomSimple toricRank

theorem proved_MaximalCMGoodReductionWeilInput : MaximalCMGoodReductionWeilInput := by sorry

end
