import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveShafarevich.LogarithmicCharts

/-! Numerical and geometric hypotheses on a family of projective charts.
The index of a chart includes its height presentations and integral model.
The point on the resolved space belongs to Y, its image belongs to X. -/

variable {W X Y : Type*}

/-- Each eligible chart carries a polarized variation immersive somewhere. -/
def PeriodInput (eligible immersive : W → Prop) : Prop :=
  ∀ w, eligible w → immersive w

/-- Bigness on the compactification, with only the inverse boundary marked. -/
def BrunebarbeCadorel (immersive bigLog : W → Prop) : Prop :=
  ∀ w, immersive w → bigLog w

/-- A nonzero section comparing the log canonical bundle with the pullback.
Its zero set has already been removed in the predicate regular. -/
def KodairaComparison (bigLog : W → Prop) (k : W → ℕ)
    (regular : W → Y → Prop) (π : W → Y → X) (h : X → ℝ)
    (logHeight : W → Y → ℝ) (err : W → ℝ) : Prop :=
  ∀ w, bigLog w → 0 < k w ∧ ∀ y, regular w y →
    h (π w y) ≤ k w * logHeight w y + err w

/-- Bounded-degree inequality with an exceptional set and integer constant
depending on the relative degree bound and the rational tolerance. -/
def TruncatedVojta (degree : W → Y → ℕ) (boundary : W → Set Y)
    (properClosed : W → Set Y → Prop) (canonical ample discr count : W → Y → ℝ)
    (exception : W → ℕ → ℚ → Set Y) (constant : W → ℕ → ℚ → ℕ) : Prop :=
  ∀ w r ε, 0 < r → 0 < ε →
    properClosed w (exception w r ε) ∧ boundary w ⊆ exception w r ε ∧
    0 < constant w r ε ∧ ∀ y, degree w y ≤ r → y ∉ exception w r ε →
      canonical w y ≤ discr w y + count w y + (ε : ℝ) * ample w y + constant w r ε

/-- The chart for a singular subvariety is only required above a dense locus. -/
def ResolutionLift (locus : W → X → Prop) (regular : W → Y → Prop)
    (π : W → Y → X) (degree : W → Y → ℕ) (r : ℕ) : Prop :=
  ∀ w x, locus w x → ∃ y, π w y = x ∧ regular w y ∧ degree w y ≤ r

/-- Compatibility of reduced supports wherever the model comparison is valid. -/
def BoundaryContact (integral : X → Prop) (π : W → Y → X)
    (count : W → Y → ℝ) (loss : W → ℝ) : Prop :=
  ∀ w y, integral (π w y) → count w y ≤ loss w

def tolerance (n : ℕ) : ℚ := 1 / (2 * (n : ℚ))

theorem tolerance_pos {n : ℕ} (hn : 0 < n) : 0 < tolerance n := by
  unfold tolerance
  positivity

theorem absorb {n : ℕ} (hn : 0 < n) {h l d t c e : ℝ}
    (hs : h ≤ n * l + e)
    (hv : l ≤ d + t + (tolerance n : ℝ) * h + c) :
    h ≤ 2 * ((n : ℝ) * (d + t + c) + e) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have cancel : (n : ℝ) * ((tolerance n : ℝ) * h) = h / 2 := by
    unfold tolerance
    push_cast
    field_simp
  linarith only [hs, cancel, mul_le_mul_of_nonneg_left hv hp.le]

theorem on_chart
    {eligible immersive bigLog : W → Prop} {k : W → ℕ}
    {π : W → Y → X} {degree : W → Y → ℕ} {regular : W → Y → Prop}
    {h : X → ℝ} {l d t : W → Y → ℝ} {e b : W → ℝ}
    {boundary : W → Set Y} {closed : W → Set Y → Prop}
    {z : W → ℕ → ℚ → Set Y} {c : W → ℕ → ℚ → ℕ}
    {integral : X → Prop} {r : ℕ} {w : W} {y : Y} {D : ℝ}
    (period : PeriodInput eligible immersive)
    (curvature : BrunebarbeCadorel immersive bigLog)
    (sectionBound : KodairaComparison bigLog k regular π h l e)
    (vojta : TruncatedVojta degree boundary closed l (fun i u => h (π i u)) d t z c)
    (model : BoundaryContact integral π t b)
    (hw : eligible w) (hr : 0 < r) (hy : regular w y)
    (hx : integral (π w y)) (hd : d w y ≤ D) (hf : degree w y ≤ r)
    (hz : y ∉ z w r (tolerance (k w))) :
    h (π w y) ≤ 2 * (k w * (D + b w + c w r (tolerance (k w))) + e w) := by
  obtain ⟨hk, hs⟩ := sectionBound w (curvature w (period w hw))
  have hv := (vojta w r _ hr (tolerance_pos hk)).2.2.2 y hf hz
  refine absorb hk (hs y hy) ?_
  exact hv.trans (add_le_add_left (add_le_add_left (add_le_add hd (model w y hx)) _) _)

/-- Separating the claim of bigness from the termination of a section search. -/
theorem first_section (existsAt : ℕ → Prop) [DecidablePred existsAt]
    (eventual : ∃ m, 0 < m ∧ existsAt m) :
    ∃ k, 0 < k ∧ existsAt k ∧ ∀ j, 0 < j → j < k → ¬ existsAt j := by
  refine ⟨Nat.find eventual, (Nat.find_spec eventual).1, (Nat.find_spec eventual).2, ?_⟩
  intro j hj hlt hs
  exact Nat.find_min eventual hlt ⟨hj, hs⟩

end EffectiveShafarevich.LogarithmicCharts

#print axioms EffectiveShafarevich.LogarithmicCharts.tolerance_pos
#print axioms EffectiveShafarevich.LogarithmicCharts.absorb
#print axioms EffectiveShafarevich.LogarithmicCharts.on_chart
#print axioms EffectiveShafarevich.LogarithmicCharts.first_section
