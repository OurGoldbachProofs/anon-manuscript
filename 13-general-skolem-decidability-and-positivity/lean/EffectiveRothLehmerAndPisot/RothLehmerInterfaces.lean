module
public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveRothLehmerAndPisot

/-- Numerical data for one fixed variety, model and pair of height presentations. -/
structure HeightProblem (Point Code : Type) where
  boundary : Set Point
  closedSet : Code → Set Point
  fieldDegree : Point → ℕ
  logCanonical : Point → ℝ
  auxiliary : Point → ℝ
  discriminant : Point → ℝ
  contact : Point → ℝ

structure TruncatedAnswer {Point Code : Type} (X : HeightProblem Point Code)
    (r : ℕ) (ε : ℚ) where
  equations : Code
  constant : ℕ
  positive : 0 < constant
  proper : X.closedSet equations ≠ Set.univ
  contains : X.boundary ⊆ X.closedSet equations
  estimate : ∀ x, x ∉ X.closedSet equations → X.fieldDegree x ≤ r →
    X.logCanonical x ≤ X.discriminant x + X.contact x + (ε : ℝ) * X.auxiliary x + constant

/-- Input at positive relative degree and rational tolerance. -/
def TheoremA {Point Code : Type} (X : HeightProblem Point Code) :=
  (r : ℕ) → 0 < r → (ε : ℚ) → 0 < ε → TruncatedAnswer X r ε

/-- The containing field may vary. The contact is at 0, 1 and infinity with no exclusions. -/
structure ThreeMarks (Point FieldCode : Type) where
  admissible : Point → Prop
  absoluteDegree : Point → ℕ
  contains : FieldCode → Point → Prop
  height : Point → ℝ
  contact : FieldCode → Point → ℝ
  disc : FieldCode → ℝ

structure EffectiveABC {Point FieldCode : Type} (T : ThreeMarks Point FieldCode) where
  cost : ℕ → ℚ → ℕ
  estimate : ∀ b : ℕ, 0 < b → ∀ η : ℚ, 0 < η →
    ∀ x, T.admissible x → T.absoluteDegree x ≤ b → ∀ E, T.contains E x →
    T.height x ≤ (1 + (η : ℝ)) * (T.contact E x + T.disc E) + cost b η

theorem three_marks_transfer {height contact disc C η : ℝ} (he : 0 < η)
    (h : height ≤ disc + contact + η / (1 + η) * height + C) :
    height ≤ (1 + η) * (contact + disc) + (1 + η) * C := by
  have hp : 0 < 1 + η := by positivity
  have t := mul_le_mul_of_nonneg_left h hp.le
  field_simp at t
  linarith

theorem disc_transfer {oldContact newContact oldDisc newDisc η : ℝ} (hη : 0 ≤ η)
    (loss : oldContact - newContact ≤ newDisc - oldDisc) :
    (1 + η) * (oldContact + oldDisc) ≤ (1 + η) * (newContact + newDisc) :=
  mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The exceptional points on the line are returned as a finite list of rational points.
The count is normalized over the rational field. -/
structure MarkedLine (d : ℕ) (η : ℝ) where
  height : ℚ → ℝ
  full : ℚ → ℝ
  truncated : ℚ → ℝ
  exceptionSet : Finset ℚ
  cost : ℕ
  estimate : ∀ x, x ∉ exceptionSet →
    d * height x ≤ truncated x + η * height x + cost
  truncates : ∀ x, x ≠ 0 → truncated x ≤ full x

theorem specialize_line {Point Code : Type} {X : HeightProblem Point Code}
    (alg : TheoremA X) (η : ℚ) (he : 0 < η) (x : Point) (d : ℕ)
    (hout : x ∉ X.closedSet (alg 1 (by decide) η he).equations)
    (hq : X.fieldDegree x = 1) (hd : X.discriminant x = 0)
    (hk : X.logCanonical x = d * X.auxiliary x) :
    d * X.auxiliary x ≤ X.contact x + (η : ℝ) * X.auxiliary x +
      (alg 1 (by decide) η he).constant := by
  simpa [hd, hk] using (alg 1 (by decide) η he).estimate x hout hq.le

#print axioms three_marks_transfer
#print axioms disc_transfer
#print axioms specialize_line

end EffectiveRothLehmerAndPisot
