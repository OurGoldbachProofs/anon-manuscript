module

public import CharTwoPadicLittlewoodNumberWalls.PlwFrameComplete
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Field.ZMod

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

/-! In characteristic two the signs disappear. Only the prime field forces unit ratios. -/

namespace Plw

variable {K : Type*} [Field K] [CharP K 2] {d k : ℕ} {n : ℤ}

theorem evenFrameRatios {S : ℤ → K} (h : CappedRun S d n k) :
    ratio (edgeA S d n) * ratio (edgeD S d n k) =
      ratio (edgeB S d n) * ratio (edgeC S d n k) := by
  simpa [CharTwo.neg_one_eq_one] using ratioLaw h

theorem binaryUnit : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide

theorem binaryGeometric {u : ℕ → ZMod 2} (h : Geometric u k) :
    ratio u = 1 ∧ ∀ i ≤ k+1, u i = 1 := by
  have one (i : ℕ) (hi : i ≤ k+1) := binaryUnit _ (h i hi).1
  exact ⟨by rw [ratio, one 1 (by omega), one 0 (by omega), div_one], one⟩

theorem binaryOuter {S : ℤ → ZMod 2} (h : CappedRun S d n k) (i : ℕ) (hi : i ≤ k+1) :
    edgeE S d n i + edgeF S d n i = edgeH S d n k i + edgeG S d n k i := by
  obtain ⟨a,ha⟩ := binaryGeometric (geomTop h.1 h.2.1)
  obtain ⟨b,hb⟩ := binaryGeometric (geomLeft h)
  obtain ⟨c,hc⟩ := binaryGeometric (geomRight h)
  obtain ⟨e,he⟩ := binaryGeometric (geomBottom h)
  simpa [OuterLaw, CharTwo.neg_one_eq_one, a, b, c, e, ha i hi, hb i hi, hc i hi, he i hi]
    using outerFrame h i hi

/-- Every positive side occurs, with zeros on the outer frame. -/
theorem binaryAnySize (k : ℕ) (hk : 0 < k) :
    ∃ S : ℤ → ZMod 2, CappedRun S 0 0 k ∧
      (∀ i j : ℕ, i < k → j < k → wall S (i+1) (j+1) = 0) ∧ edgeE S 0 0 0 = 0 := by
  let S : ℤ → ZMod 2 := fun z => if 0 < z ∧ z ≤ k then 0 else 1
  have h : CappedRun S 0 0 k := by
    refine ⟨hk, ?_, by simp [S], by simp [S]⟩
    intro j hj
    rw [wall_one, wall_zero]
    exact ⟨ite_eq_left (by omega), one_ne_zero⟩
  refine ⟨S,h,fun i j hi hj => ?_,by simp [edgeE, previous]⟩
  simpa using topRun_square h.2.1 i j hi hj

end Plw
