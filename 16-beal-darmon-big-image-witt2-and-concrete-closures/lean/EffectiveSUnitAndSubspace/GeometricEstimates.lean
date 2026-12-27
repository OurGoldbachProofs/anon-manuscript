import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveSUnitAndSubspace.GeometricEstimates

/-! Numerical interfaces on the indicated good chart. All local sums use absolute
weights. Geometry supplies the chart and its degree restriction. Parameters in
these signatures are values at a point unless they explicitly range over points. -/

def TruncatedVojta (logCanonical disc reduced ample tolerance constant : ℝ) : Prop :=
  logCanonical ≤ disc + reduced + tolerance * ample + constant

def ResolvedHeight (multiple : ℕ) (ambient logCanonical error : ℝ) : Prop :=
  0 < multiple ∧ ambient ≤ (multiple : ℝ) * logCanonical + error

def GoodReduction (reduced support loss : ℝ) : Prop :=
  reduced ≤ support + loss

def DiscriminantTransfer (oldDisc oldCount newDisc newCount : ℝ) : Prop :=
  oldDisc + oldCount ≤ newDisc + newCount

def EffectiveNorthcott {X : Type*} (height : X → ℝ) (cap : ℝ) (out : Finset X) : Prop :=
  ∀ x, height x ≤ cap → x ∈ out

def TorusAlternative {T F I : Type*} [Monoid T] [Field F] [Fintype I]
    (big : Prop) (point : I → F) : Prop :=
  big ∨ ∃ χ : I → T →* F, (∃ i, χ i ≠ 1) ∧ ∀ t, ∑ i, point i * χ i t = 1

def CotangentDeterminant {Q : Type*} (logDegree euler : Q → ℝ)
    (embedding tolerance constant : ℝ) : Prop :=
  ∀ q, logDegree q ≤ euler q + tolerance * embedding + constant

def MetricChange {Q : Type*} (logDegree ordinaryDegree euler loss : Q → ℝ)
    (error : ℝ) : Prop :=
  ∀ q, euler q ≤ loss q ∧ ordinaryDegree q ≤ logDegree q - loss q + error

def LatticeTransference {Q : Type*} (mixed : Q → ℝ) (short error : ℝ) : Prop :=
  ∀ B : ℝ, (∀ q, mixed q ≤ B) → short ≤ B + error

def ExceptionalDivisor (gcdHeight exceptional error : ℝ) : Prop :=
  gcdHeight ≤ exceptional + error

def MovingBoundary (d support disc xHeight count error : ℝ) : Prop :=
  (d - 1 - 1/4) * xHeight ≤ disc + support + count + error

def DirichletRank (arch finite rank : ℕ) : Prop :=
  rank + 1 = arch + finite

theorem different_compensates {v : Type*} (s : Finset v)
    (loss different : v → ℝ) (disc count disc' count' : ℝ)
    (h : ∀ w ∈ s, loss w ≤ different w)
    (hc : count - count' ≤ ∑ w ∈ s, loss w)
    (hd : ∑ w ∈ s, different w ≤ disc' - disc) :
    DiscriminantTransfer disc count disc' count' := by
  have hle := (hc.trans (Finset.sum_le_sum h)).trans hd
  unfold DiscriminantTransfer
  linarith

theorem unit_chart {k : ℕ} {h logK delta N B C E S : ℝ}
    (comparison : ResolvedHeight k h logK E)
    (input : TruncatedVojta logK delta N h (1 / (2 * (k : ℝ))) C)
    (model : GoodReduction N S B) :
    h ≤ 2 * ((k : ℝ) * (delta + S + B + C) + E) := by
  obtain ⟨hk,he⟩ := comparison
  unfold TruncatedVojta at input
  unfold GoodReduction at model
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  have aux : (k : ℝ) * (1 / (2 * (k : ℝ)) * h) = h/2 := by field_simp
  linarith [mul_le_mul_of_nonneg_left input hp.le, mul_le_mul_of_nonneg_left model hp.le]

theorem mixed_basis {Q : Type*} {logD euler mixed loss : Q → ℝ}
    {h t C B R short : ℝ}
    (cot : CotangentDeterminant logD euler h t C)
    (change : MetricChange logD mixed euler loss B)
    (mahler : LatticeTransference mixed short R) :
    short ≤ t * h + C + B + R := by
  apply mahler
  intro q
  obtain ⟨h₁,h₂⟩ := change q
  linarith [cot q]

theorem blowup_chart {g e h t C err delta count S bad : ℝ}
    (input : TruncatedVojta e delta count h t C)
    (pullback : ExceptionalDivisor g e err)
    (model : GoodReduction count S bad) :
    g ≤ t * h + (delta + S + bad + C + err) := by
  unfold TruncatedVojta at input
  unfold ExceptionalDivisor at pullback
  unfold GoodReduction at model
  linarith

theorem relative_rank_positive {a b r c d s : ℕ}
    (base : DirichletRank a b r) (extension : DirichletRank c d s) :
    r < s ↔ a + b < c + d := by
  unfold DirichletRank at *
  omega

end EffectiveSUnitAndSubspace.GeometricEstimates

#print axioms EffectiveSUnitAndSubspace.GeometricEstimates.different_compensates
#print axioms EffectiveSUnitAndSubspace.GeometricEstimates.unit_chart
#print axioms EffectiveSUnitAndSubspace.GeometricEstimates.mixed_basis
#print axioms EffectiveSUnitAndSubspace.GeometricEstimates.blowup_chart
#print axioms EffectiveSUnitAndSubspace.GeometricEstimates.relative_rank_positive
