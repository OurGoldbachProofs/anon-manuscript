import Mathlib
import EffectiveSUnitAndSubspace.PowerCurveCuts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveSUnitAndSubspace.MinimalRatioBounds

/-! Passing from nondegenerate affine lists to arbitrary minimal relations.
All bound functions take the coefficient heights into account upstream. -/

variable {I F : Type*} [Field F] [DecidableEq I]

def OnSupport (u : F → Prop) (s : Finset I) (z : I → F) : Prop :=
  ∀ i ∈ s, u (z i)

def UnitListEstimate (u : F → Prop) (height : F → ℝ) (B : ℝ) (I : Type*) : Prop :=
  ∀ s : Finset I, ∀ z : I → F, OnSupport u s z →
    ∑ i ∈ s, z i = 1 → (∀ t ⊆ s, t.Nonempty → ∑ i ∈ t, z i ≠ 0) →
    ∀ i ∈ s, height (z i) ≤ B

theorem block_height {u : F → Prop} {height : F → ℝ} {B : ℝ}
    (input : UnitListEstimate u height B I)
    (closed : ∀ x y, u x → u y → u (x / (-y)))
    (even : ∀ x, height (-x) = height x)
    (z : I → F) (hn : ∀ i, z i ≠ 0) (hu : ∀ i, u (z i)) :
    PowerCurveCuts.BlockHeight z height B := by
  intro s hs i hi j hj ne
  obtain ⟨sum,clean⟩ := FactorPartitions.normalize hs hj (hn j)
  have h := input (s.erase j) (fun k => z k / (-z j))
    (fun k _ => closed _ _ (hu k) (hu j)) sum clean i (Finset.mem_erase.mpr ⟨ne,hi⟩)
  simpa only [div_neg, even] using h

theorem power_cut [Fintype I] [Nonempty I] {u : F → Prop} {height : F → ℝ} {B : ℝ}
    (input : UnitListEstimate u height B I)
    (closed : ∀ x y, u x → u y → u (x / (-y)))
    (even : ∀ x, height (-x) = height x)
    (a b : I → F) (n : ℕ) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (support : ∀ i, u (a i * b i^n))
    (power : PowerCurveCuts.PowerHeight height) {gap coeff : ℝ}
    (pos : 0 < gap) (lower : ∀ i j, i ≠ j → gap ≤ height (b i / b j))
    (upper : ∀ i j, i ≠ j → height (a i / a j) ≤ coeff)
    (cut : ∑ i, a i * b i^n = 0) :
    (n : ℝ) ≤ (B + coeff) / gap := by
  apply PowerCurveCuts.index_bound a b n height ha hb power pos lower upper _ cut
  exact block_height input closed even _ (fun i => mul_ne_zero (ha i) (pow_ne_zero n (hb i)))
    support

theorem power_constant {A slope : ℝ} (hs : 0 ≤ slope) {N : ℕ} {g : ℕ → ℝ}
    (cut : ℕ → Prop) (indices : ∀ i, cut i → i ≤ N)
    (ambient : ∀ i, ¬cut i → g i ≤ A + slope * i)
    (C : ℝ) (dominates : A ≤ C) (prefixBound : ∀ i ≤ N, g i ≤ C)
    (i : ℕ) : Real.exp (g i) ≤ Real.exp C * Real.exp (slope * i) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  by_cases h : cut i
  · exact (prefixBound i (indices i h)).trans
      (le_add_of_nonneg_right (mul_nonneg hs (Nat.cast_nonneg i)))
  · exact (ambient i h).trans (add_le_add_left dominates _)

end EffectiveSUnitAndSubspace.MinimalRatioBounds

#print axioms EffectiveSUnitAndSubspace.MinimalRatioBounds.block_height
#print axioms EffectiveSUnitAndSubspace.MinimalRatioBounds.power_cut
#print axioms EffectiveSUnitAndSubspace.MinimalRatioBounds.power_constant
