import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveSUnitAndSubspace.ArithmeticInputs

/-! Interfaces for a fixed admissible geometric input. The caller fixes the
ground field, variety, boundary, big bundle, model, excluded places and height
presentations. Z is the type of closed-set codes, X the algebraic points, and
proper and onBoundary refer to the fixed pair. Algorithms return actual codes.
Computability of the suppliers is a separate mathematical assertion. -/

variable {X Z : Type*}

def TruncationAlgorithm (proper : Z → Prop) (inside : Z → X → Prop)
    (onBoundary : X → Prop) (degree : X → ℕ)
    (logCanonical discriminant count bigHeight : X → ℝ)
    (cut : ℕ → ℚ → Z) (constant : ℕ → ℚ → ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ t : ℚ, 0 < t →
    proper (cut r t) ∧ 0 < constant r t ∧
    (∀ x, onBoundary x → inside (cut r t) x) ∧
    ∀ x, degree x ≤ r → ¬inside (cut r t) x →
      logCanonical x ≤ discriminant x + count x + (t : ℝ)*bigHeight x + constant r t

/-- Only degree one and rank one are needed. Q x indexes all rational lines. -/
def CotangentAlgorithm (Q : X → Type*) (proper : Z → Prop) (inside : Z → X → Prop)
    (onBoundary : X → Prop) (embedding : X → ℝ)
    (degree euler : (x : X) → Q x → ℝ) (cut : ℚ → Z) (constant : ℚ → ℕ) : Prop :=
  ∀ t : ℚ, 0 < t → proper (cut t) ∧ 0 < constant t ∧
    ∀ x, ¬onBoundary x → ¬inside (cut t) x →
      ∀ q, degree x q ≤ euler x q + (t : ℝ) * embedding x + constant t

/-- Geometry of one resolution. The exceptional image is indexed downstairs. -/
def ResolutionChart {Y : Type*} (map : Y → X) (lift : X → Y)
    (discarded boundary : X → Prop) (total : Y → Prop) : Prop :=
  (∀ x, ¬discarded x → map (lift x) = x) ∧
  (∀ y, ¬discarded (map y) → lift (map y) = y) ∧
  ∀ y, total y ↔ boundary (map y)

/-- Varying the number field is handled by absolute degree. -/
def NorthcottAlgorithm (height : X → ℝ) (degree : X → ℕ)
    (output : ℕ → ℕ → Finset X) : Prop :=
  ∀ d m : ℕ, ∀ x, degree x ≤ d → height x ≤ m → x ∈ output d m

def SmallHeightGap (height : X → ℝ) (degree : X → ℕ) (excluded : X → Prop)
    (bound : ℕ → ℚ) : Prop :=
  ∀ d : ℕ, 0 < bound d ∧ ∀ x, degree x ≤ d → ¬excluded x → (bound d : ℝ) ≤ height x

def UnitGenerators {G : Type*} [CommGroup G] (U : Subgroup G) (generators : Finset G) :
    Prop := Subgroup.closure (generators : Set G) = U

def LocalPrincipalization {P : Type*} (order : P → ℕ) (left right : P → ℕ) : Prop :=
  ∀ p k, k ≤ order p ↔ k ≤ left p ∧ k ≤ right p

theorem min_formula {P : Type*} {order a b : P → ℕ}
    (localData : LocalPrincipalization order a b) (p : P) :
    order p = min (a p) (b p) := by
  apply le_antisymm
  · exact le_min_iff.mpr ((localData p _).mp le_rfl)
  · exact (localData p _).mpr ⟨min_le_left _ _, min_le_right _ _⟩

theorem lift_avoids {Y : Type*} {map : Y → X} {lift : X → Y}
    {discarded boundary : X → Prop} {total : Y → Prop}
    (resolution : ResolutionChart map lift discarded boundary total)
    {x : X} (hx : ¬discarded x) (hb : ¬boundary x) : ¬total (lift x) := by
  rw [resolution.2.2, resolution.1 x hx]
  exact hb

theorem specialization {proper : Z → Prop} {inside : Z → X → Prop}
    {onBoundary : X → Prop} {degree : X → ℕ}
    {logCanonical discriminant count bigHeight : X → ℝ}
    {cut : ℕ → ℚ → Z} {constant : ℕ → ℚ → ℕ}
    (input : TruncationAlgorithm proper inside onBoundary degree logCanonical
      discriminant count bigHeight cut constant)
    {r : ℕ} (hr : 1 ≤ r) {t : ℚ} (ht : 0 < t) {x : X} (hd : degree x ≤ r)
    (good : ¬inside (cut r t) x) :
    ¬onBoundary x ∧ logCanonical x ≤ discriminant x + count x +
      (t : ℝ)*bigHeight x + constant r t := by
  obtain ⟨_,_,hb,h⟩ := input r hr t ht
  exact ⟨fun hx => good (hb x hx), h x hd good⟩

theorem short_lines {Q : X → Type*} {proper : Z → Prop} {inside : Z → X → Prop}
    {onBoundary : X → Prop} {embedding : X → ℝ}
    {degree euler : (x : X) → Q x → ℝ} {cut : ℚ → Z} {constant : ℚ → ℕ}
    (input : CotangentAlgorithm Q proper inside onBoundary embedding degree euler cut constant)
    {t : ℚ} (ht : 0 < t) {x : X} (hb : ¬onBoundary x) (hg : ¬inside (cut t) x) :
    ∀ q, degree x q - euler x q ≤ (t : ℝ) * embedding x + constant t := by
  intro q
  linarith [(input t ht).2.2 x hb hg q]

theorem complete_small_set {height : X → ℝ} {degree : X → ℕ}
    {output : ℕ → ℕ → Finset X} (north : NorthcottAlgorithm height degree output)
    {d : ℕ} {H : ℝ} {x : X} (hd : degree x ≤ d) (hh : height x ≤ H) :
    x ∈ output d ⌈H⌉₊ := north _ _ _ hd (hh.trans (Nat.le_ceil H))

end EffectiveSUnitAndSubspace.ArithmeticInputs

#print axioms EffectiveSUnitAndSubspace.ArithmeticInputs.min_formula
#print axioms EffectiveSUnitAndSubspace.ArithmeticInputs.lift_avoids
#print axioms EffectiveSUnitAndSubspace.ArithmeticInputs.specialization
#print axioms EffectiveSUnitAndSubspace.ArithmeticInputs.short_lines
#print axioms EffectiveSUnitAndSubspace.ArithmeticInputs.complete_small_set
