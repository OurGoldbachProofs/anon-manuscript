module
public import PrescribedAllQGoldbach.CoreLemmasMarks
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

@[expose] public section
namespace PrescribedAllQGoldbach
noncomputable section

/-- Independent finite inputs to the character and recurrence estimates. -/
structure LocalInputs : Prop where
  criticalFibres : ∀ (K : Type) [Field K] [Fintype K] [CharP K 2], ∀ (B J W : Polynomial K) (l : ℕ), B.Monic → Squarefree B → J ≠ 0 → W.degree < ↑(B.natDegree + l / 2) → Set.ncard {Z : Polynomial K | Z.degree < ↑(B.natDegree + l) ∧ Polynomial.derivative (B * J^2 * Z) = (J * W)^2} = Fintype.card K ^ ((l+1)/2)
  roughSupport : ∀ (K : Type) [Field K] [Fintype K] , ∀ (F : Polynomial K) (y : ℕ), F ≠ 0 → 0 < y → Set.ncard {B : Polynomial K | B.Monic ∧ Squarefree B ∧ B ∣ F ∧ ∀ P : Polynomial K, Irreducible P → P ∣ B → y ≤ P.natDegree} ≤ 2 ^ (F.natDegree / y)
  privateCubic : ∀ (K : Type) [Field K] [Fintype K] [CharP K 2], ∀ (ψ : K → ℝ), ψ 0 = 1 → (∀ x y, ψ (x+y) = ψ x * ψ y) → (∃ z, ψ z ≠ 1) → ∀ A B C D : K, A ≠ 0 → (∑ w : K, ψ (A*w^3+B*w^2+C*w+D))^2 ≤ 4 * (Fintype.card K : ℝ)
  hankelTail : ∀ (K : Type) [Field K] [Fintype K] , ∀ (s : ℕ → K) (l h r : ℕ), r < min l h → (Matrix.of (fun (i : Fin l) (j : Fin h) => s (i.val + j.val))).rank ≤ r → ∃ e ≤ r, ∃ c : Fin e → K, ∀ j : ℕ, j + e < l + h - 1 - (r - e) → s (j+e) = ∑ i : Fin e, c i * s (j+i.val)
  cubicJet : ∀ (K : Type) [Field K] [Fintype K] [CharP K 3], ∀ M B : Polynomial K, M.Monic → Squarefree M → 0 < M.natDegree → IsCoprime B M → Set.ncard {C : Polynomial K | C.degree < ↑(3*M.natDegree) ∧ M^3 ∣ B * Polynomial.derivative C - Polynomial.derivative B * C} = Fintype.card K ^ M.natDegree

variable {K : Type} [Field K] [Fintype K]

/-- A common cutoff, kernel and finite partition for one accuracy. -/
structure Schedule where
  y : ℕ
  binaryOrCubic : Bool
  cells : Finset ℕ
  cost : ℕ → ℝ

def Schedule.t (S : Schedule) : ℝ := if S.binaryOrCubic then 37/100 else 24/100
def Schedule.c (S : Schedule) : ℝ := if S.binaryOrCubic then 1 else 93/100

def Schedule.g (S : Schedule) (u : ℝ) : ℝ :=
  let i := Nat.floor (7200*u)
  if S.binaryOrCubic || i < 2400 then 0 else
    (if i < 2424 then 1334 else if i < 2448 then 588 else if i < 2484 then 313 else
     if i < 2520 then 188 else if i < 2556 then 124 else if i < 2592 then 77 else
     if i < 2628 then 46 else if i < 2664 then 26 else if i < 2699 then 21 else 0 : ℝ)/100

def Schedule.tag (S : Schedule) (z : ℝ × ℝ) : ℕ :=
  let u := min z.1 z.2
  let v := max z.1 z.2
  if S.binaryOrCubic then (if v ≤ 4735/10000 then 0 else 1)
  else if 1/3 ≤ u ∧ v < 48/100 then 1 + Nat.pair (Nat.floor (7200*u)) (Nat.floor (7200*v))
  else 0

def correction (S : Schedule) (A : Datum K) (z : ℝ × ℝ) :=
  (S.g z.1 * (z.2-1/3) + S.g z.2 * (z.1-1/3)) * centred A S.y z.1 z.2

def moment (A : Datum K) (S : Schedule) :=
  block (fun z => z.1*z.2*centred A S.y z.1 z.2) (grid A.n) (grid A.n)

/-- Bounds on the individual tests at a common tolerance, after taking strict margins. -/
structure TestBounds (A : Datum K) (S : Schedule) (η : ℝ) : Prop where
  regime : (S.binaryOrCubic = true ↔ smallChar K)
  unsigned : |ratio A - 1 - moment A S| ≤ η
  zeroMarks : |moment A S - block (weighted A S.y S.c) (grid A.n) (grid A.n)| ≤ η
  leftStrip : |block (weighted A S.y S.c) (low A.n S.t) (grid A.n) -
    S.c * centred A S.y 0 0 / 3| ≤ η
  rightStrip : |block (weighted A S.y S.c) (grid A.n) (low A.n S.t) -
    S.c * centred A S.y 0 0 / 3| ≤ η
  overlap : |block (weighted A S.y S.c) (low A.n S.t) (low A.n S.t) -
    kernel S.c 0 0 * centred A S.y 0 0| ≤ η
  singleton : |block (correction S A) (outside A.n S.t) (outside A.n S.t)| ≤ η
  cover : ∀ z ∈ outside A.n S.t ×ˢ outside A.n S.t, S.tag z ∈ S.cells
  rectangle : ∀ i ∈ S.cells,
    |∑ z ∈ (outside A.n S.t ×ˢ outside A.n S.t) with S.tag z = i,
      (weighted A S.y S.c z - correction S A z)| ≤ S.cost i
  rounding : ∑ i ∈ S.cells, S.cost i ≤ allowance K + η

structure Analytic (K : Type) [Field K] [Fintype K] : Prop where
  euler : ∀ A : Datum K, 0 < prediction A
  tests : ∀ s : ℕ → Datum K, sublinear s → ∀ η : ℝ, 0 < η →
    ∀ᶠ i in Filter.atTop, ∃ S : Schedule, TestBounds (s i) S η

end
end PrescribedAllQGoldbach
