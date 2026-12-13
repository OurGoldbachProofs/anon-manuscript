import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/- Arithmetic evaluators are parameters. In each family the same index must
refer to the same field and model throughout the inequalities. -/

def VojtaProductInput {K : Type} [Field K] [CharZero K] {β : ℕ → Type}
    (degree : ∀ m, β m → ℕ) (coord : ∀ m, β m → Fin m → K)
    (height : ∀ m, β m → Fin m → ℝ) (disc unionCount : ∀ m, β m → ℝ) : Prop :=
  ∀ m D : ℕ, 1 ≤ m → 1 ≤ D →
    ∃ C : ℝ, 0 < C ∧ ∃ G : MvPolynomial (Fin m) ℚ, G ≠ 0 ∧
      ∀ x : β m, degree m x ≤ D → MvPolynomial.aeval (coord m x) G ≠ 0 →
        (1 / 2 : ℝ) * ∑ i, height m x i ≤ disc m x + unionCount m x + C

def SylvesterBadPrimeAndHeightInput {ι α : Type} (deg : ι → ℕ)
    (H : ι → ℝ) (bad : ι → Finset α → ℝ) (h canonical : ι → α → ℝ) : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    let R := 2 * (d : ℝ) + Real.log (Nat.factorial (2*d))
    let A := R / ((d : ℝ) - 1)
    0 < A ∧ 0 < R ∧ ∀ i, deg i = d →
      (∀ P, |h i P - canonical i P| ≤ A * H i) ∧
      ∀ T, bad i T ≤ R * H i

def NonGrowingFieldDiscriminantInput {ι α : Type} (degree : ι → ℕ)
    (H : ι → ℝ) (h : ι → α → ℝ) (disc : ι → Finset α → ℝ) : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∀ b : ℝ, 1 ≤ b →
    let L := D * (b + 2 * Real.log (D + 1)) + Real.log (D + 1)
    let C := ((D : ℝ) - 1) * (Real.log 2 + 2 * (D + 1) * L)
    0 ≤ C ∧
      (∀ i, degree i ≤ D → ∀ T : Finset α, (∀ x ∈ T, h i x ≤ b * H i) →
        disc i T ≤ C * H i) ∧
      ∀ H₀ : ℝ, 1 ≤ H₀ →
        let U := ⌈(2 : ℝ)^D * Real.exp (D * b * H₀)⌉₊ + 1
        let N := 1 + D * (2*U + 1)^(D+1)
        ∀ i, degree i ≤ D →
        ∀ S : Finset α, (∀ x ∈ S, h i x ≤ b * H₀) → S.card ≤ N

def BakerIterationDeterminantInput {α : Type} (d : ℕ) (A H : ℝ)
    (canonical : α → ℝ) (T : Finset α) (e : α → α → ℝ)
    (good : ℕ → Prop) (basisVal : ℕ → ℕ → ℤ) (J : ℕ → Finset α → ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ b : ℝ, 0 ≤ b →
    ∀ Q : Finset α, Q ⊆ T → Q.card = d^k → (∀ x ∈ Q, canonical x ≤ b * H) →
      (∀ w, 0 ≤ J k Q w ∧ (good w → basisVal k w = 0)) ∧
      let q := d^k
      (∑ x ∈ Q, ∑ y ∈ Q, e x y) ≤ 2 * ((q : ℝ) * ((q : ℝ) - 1) * b * H +
        q * ((d : ℝ) - 1) * k * A * H + Real.log (Nat.factorial q))

def MinorHeightInterpolationInput {α : Type} (d : ℕ) (H : ℝ)
    (f : α → α) (h : α → ℝ) : Prop :=
  ∀ S : Finset α, S.card = 2*d+1 →
    H - 1 ≤ (∑ x ∈ S, ((d : ℝ) * h x + h (f x))) + Real.log (Nat.factorial (2*d+1))

def QuadraticHalfHeightAndDynatomicInput {α : Type} (D : ℕ)
    (portrait : ℕ → ℕ → Set α) (disc hc : α → ℝ) (base : ℕ → ℝ)
    (slope : ℕ → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ m n : ℕ, 1 ≤ n →
    (∀ x ∈ portrait m n, disc x ≤ ((D : ℝ) - 1) * hc x + C) ∧
    base n + 1/2 * max 0 ((m : ℝ) - 1) ≤ slope m n ∧
    ((∀ x ∈ portrait m n, disc x ≤ ((D : ℝ) - 1) * hc x + C) →
      (D : ℝ) - 1 < slope m n → (portrait m n).Finite)
