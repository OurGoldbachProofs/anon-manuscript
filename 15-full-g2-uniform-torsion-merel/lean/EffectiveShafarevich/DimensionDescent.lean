import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveShafarevich.DimensionDescent

/-! A finite descent computed from the dimension budget. Components
supported in the boundary have no admissible input points. -/
variable {W X : Type*}

def cap (next : W → List W) (cost : W → ℕ) : ℕ → W → ℕ
  | 0, w => cost w
  | n + 1, w => (next w).foldr (fun v b => max (cap next cost n v) b) (cost w)

def Drops (dim : W → ℕ) (next : W → List W) : Prop :=
  ∀ w v, v ∈ next w → dim v < dim w

def Branches (live localChart : W → X → Prop) (next : W → List W) : Prop :=
  ∀ w x, live w x → localChart w x ∨ ∃ v ∈ next w, live v x

def NorthcottPool (h : X → ℝ) (allowed : X → Prop) (pool : ℕ → Finset X) : Prop :=
  ∀ (n : ℕ) x, allowed x → h x ≤ (n : ℝ) → x ∈ pool n

theorem keep_interior {inside : X → Prop} {supported : W → Prop} {onPiece : W → X → Prop}
    (disjoint : ∀ v x, supported v → onPiece v x → ¬ inside x)
    {xs : List W} {x : X} (hx : inside x) (cover : ∃ v ∈ xs, onPiece v x)
    [DecidablePred supported] :
    ∃ v ∈ xs.filter (fun u => !decide (supported u)), onPiece v x := by
  obtain ⟨v, hv, h⟩ := cover
  have hn : ¬supported v := fun hs => disjoint v x hs h hx
  exact ⟨v, List.mem_filter.mpr ⟨hv, by simp [hn]⟩, h⟩

theorem root_le (f : W → ℕ) (m : ℕ) (xs : List W) :
    m ≤ xs.foldr (fun w b => max (f w) b) m := by
  induction xs with
  | nil => exact le_rfl
  | cons w xs ih => exact ih.trans (le_max_right _ _)

theorem child_le (f : W → ℕ) (m : ℕ) {v : W} {xs : List W} (hv : v ∈ xs) :
    f v ≤ xs.foldr (fun w b => max (f w) b) m := by
  induction xs with
  | nil => simp at hv
  | cons w xs ih =>
    rcases List.mem_cons.mp hv with h | h
    · subst w
      exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem descent {live localChart : W → X → Prop} {next : W → List W}
    {dim cost : W → ℕ} {h : X → ℝ}
    (drop : Drops dim next) (split : Branches live localChart next)
    (bound : ∀ v x, live v x → localChart v x → h x ≤ (cost v : ℝ))
    {n : ℕ} {w : W} {x : X} (height : dim w ≤ n) (hx : live w x) :
    h x ≤ (cap next cost n w : ℝ) := by
  induction n generalizing w with
  | zero =>
    rcases split w x hx with here | ⟨v, hv, _⟩
    · exact bound w x hx here
    · exact False.elim ((Nat.not_lt_zero _) ((drop w v hv).trans_le height))
  | succ n ih =>
    rw [cap]
    rcases split w x hx with here | ⟨v, hv, hchild⟩
    · exact (bound w x hx here).trans (Nat.cast_le.mpr (root_le _ _ _))
    · exact (ih (Nat.le_of_lt_succ ((drop w v hv).trans_le height)) hchild).trans
        (Nat.cast_le.mpr (child_le _ _ hv))

theorem exact_filter {allowed : X → Prop} {h : X → ℝ} {pool : ℕ → Finset X}
    (north : NorthcottPool h allowed pool) (wanted : X → Prop) [DecidablePred wanted]
    (ok : ∀ x, wanted x → allowed x) {n : ℕ} (height : ∀ x, wanted x → h x ≤ (n : ℝ)) :
    ∀ x, x ∈ (pool n).filter wanted ↔ wanted x := by
  intro x
  rw [Finset.mem_filter]
  exact and_iff_right_of_imp fun hx => north n x (ok x hx) (height x hx)

theorem cardinality_control {wanted : X → Prop} [DecidablePred wanted] (s : Finset X) :
    (s.filter wanted).card ≤ s.card :=
  Finset.card_filter_le _ _

end EffectiveShafarevich.DimensionDescent

#print axioms EffectiveShafarevich.DimensionDescent.keep_interior
#print axioms EffectiveShafarevich.DimensionDescent.root_le
#print axioms EffectiveShafarevich.DimensionDescent.child_le
#print axioms EffectiveShafarevich.DimensionDescent.descent
#print axioms EffectiveShafarevich.DimensionDescent.exact_filter
#print axioms EffectiveShafarevich.DimensionDescent.cardinality_control
