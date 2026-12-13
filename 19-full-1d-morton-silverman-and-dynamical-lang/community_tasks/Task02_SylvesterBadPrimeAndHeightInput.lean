import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

def SylvesterBadPrimeAndHeightInput {ι α : Type} (deg : ι → ℕ)
    (H : ι → ℝ) (bad : ι → Finset α → ℝ) (h canonical : ι → α → ℝ) : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    let R := 2 * (d : ℝ) + Real.log (Nat.factorial (2*d))
    let A := R / ((d : ℝ) - 1)
    0 < A ∧ 0 < R ∧ ∀ i, deg i = d →
      (∀ P, |h i P - canonical i P| ≤ A * H i) ∧
      ∀ T, bad i T ≤ R * H i

section
variable {ι α : Type} (deg : ι → ℕ)
    (H : ι → ℝ) (bad : ι → Finset α → ℝ) (h canonical : ι → α → ℝ)

/- Sum the Sylvester estimates and pass to the normalized iterate limit. -/
variable (f : ι → α → α)
    (model : ∀ i, 2 ≤ deg i →
      let d := deg i
      let R := 2 * (d : ℝ) + Real.log (Nat.factorial (2*d))
      1 ≤ H i ∧ (∀ x, |h i (f i x) - d * h i x| ≤ R * H i) ∧
      (∀ x, Filter.Tendsto (fun n : ℕ => h i ((f i)^[n] x) / (d : ℝ)^n)
        Filter.atTop (nhds (canonical i x))) ∧
      ∀ T, bad i T ≤ 2 * d * (H i - 1) + Real.log (Nat.factorial (2*d)))
include model

-- Specialize the shared predicate to the displayed arithmetic evaluators.
local notation "SylvesterBadPrimeAndHeightInput" => _root_.SylvesterBadPrimeAndHeightInput deg H bad h canonical

theorem proved_SylvesterBadPrimeAndHeightInput : SylvesterBadPrimeAndHeightInput := by sorry

end
