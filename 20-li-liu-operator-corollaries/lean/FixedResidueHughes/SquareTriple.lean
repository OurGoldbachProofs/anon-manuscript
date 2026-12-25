import FixedResidueHughes.TraceRange
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace FixedResidueHughes
open Polynomial Finset

theorem threeRoots {K : Type} [Field K] (T : Finset K) (a : K)
    (h : ∀ x ∈ T, x^3=a) : T.card ≤ 3 := by
  apply le_trans _ (card_roots_X_pow_sub_C (by decide : 0 < 3) a)
  apply Multiset.card_le_card
  apply Finset.val_le_iff_val_subset.mpr
  intro x hx
  apply (mem_roots (X_pow_sub_C_ne_zero (by decide : 0 < 3) a)).mpr
  change (X^3-C a).eval x=0
  simp [h x hx]

theorem highDigit {R : Type} [CommRing R] (x y z a b c p : R) (hp : p^2=0) :
    (x+p*a)*(y+p*b)*(z+p*c) = x*y*z+p*(a*y*z+b*x*z+c*x*y) := by
  linear_combination (a*b*z+a*c*y+b*c*x+p*a*b*c)*hp

theorem shiftedCube {R : Type} [CommRing R] (x a p : R) (hp : p^2=0) :
    (x+p*a)^3=x^3+3*p*a*x^2 := by
  linear_combination (3*a^2*x+p*a^3)*hp

theorem equalStationary {K : Type} [Field K] (a b c x y z : K)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h₁ : a*x=c*z) (h₂ : b*y=c*z) :
    (a=0 ↔ c=0) ∧ (b=0 ↔ c=0) ∧ (c*z)^3=a*b*c*(x*y*z) := by
  have ha : (a=0 ↔ c=0) := by
    simpa [hx,hz] using (show a*x=0 ↔ c*z=0 by rw [h₁])
  have hb : (b=0 ↔ c=0) := by
    simpa [hy,hz] using (show b*y=0 ↔ c*z=0 by rw [h₂])
  refine ⟨ha,hb,?_⟩
  linear_combination -(b*y*c*z)*h₁ - (c*z)^2*h₂

theorem correlationRoots {K : Type} [Field K] (w u : K) (T : Finset K)
    (hw : w ≠ 1) (h : ∀ t ∈ T, (1-w)+u*t^2=0) : T.card ≤ 2 := by
  by_cases hu : u = 0
  · have hz : T=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact hw (sub_eq_zero.mp (by simpa [hu] using h t ht : 1-w=0)).symm
    simp [hz]
  apply le_trans _ (card_roots_X_pow_sub_C (by decide : 0 < 2) ((w-1)/u))
  apply Multiset.card_le_card
  apply Finset.val_le_iff_val_subset.mpr
  intro x hx
  apply (mem_roots (X_pow_sub_C_ne_zero (by decide : 0 < 2) _)).mpr
  change (X^2-C ((w-1)/u)).eval x=0
  rw [eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero,eq_div_iff hu]
  linear_combination h x hx

theorem squareTripleRange (δ u r g f w : ℚ)
    (hd : 0 ≤ δ) (hu : δ ≤ 1/200) (ht : u ≤ 1/10)
    (hr : 1/8 ≤ r) (hr' : r ≤ 63/500) (hg : 0 ≤ g)
    (hf : 3*g ≤ f) (hw : 3*w ≤ f) :
    let θ := 1/2+δ
    let C := 2*(2*δ+u-f+w)
    C < r+u ∧ C < 3*θ+u-1-f-(θ/2-g+r) ∧ C < θ/2-g ∧
    (3/50 ≤ g → C < 0) ∧ r+3/50 < θ/2 := by
  dsimp only
  refine ⟨?_,?_,?_,fun _ => ?_,?_⟩ <;> linarith

theorem centralSquare (δ η r : ℚ) (hu : δ ≤ 1/200)
    (he : η ≤ δ)
    (hr : 1/100 < r) (hr' : r ≤ 11/1000) :
    3*δ < 2*r ∧ δ+η < r ∧ 2*fullCost 2 r δ < basePower δ r := by
  unfold fullCost basePower
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem flankSquare (δ η r : ℚ) (hu : δ ≤ 1/200)
    (hb : η ≤ 1/25)
    (hr : 9/200 < r) (hr' : r ≤ 23/500) :
    δ+η < r ∧ 2*fullCost 1 r δ < basePower δ r := by
  unfold fullCost basePower
  constructor <;> linarith

theorem fifths (i : ℕ) : (i:ℚ)/5 ≤ 2/5 ∨ 3/5 ≤ (i:ℚ)/5 := by
  rcases le_or_gt i 2 with h|h
  · left; linarith [show (i:ℚ) ≤ 2 by exact_mod_cast h]
  · right; linarith [show 3 ≤ (i:ℚ) by exact_mod_cast (show 3 ≤ i by omega)]

theorem commonRoot (r δ η : ℚ) (hr : δ+η < r) (he : 0 < η) :
    δ < r ∧ basePower δ r + r < 1/2-η := by
  unfold basePower
  constructor <;> linarith


/-- A bounded weight left on the deleted square part still has to be
completed over its entire period. -/
theorem squareBadPeriod (δ u r g f w : ℚ)
    (hd : 0 ≤ δ) (hu : δ ≤ 1/200) (ht : u ≤ 1/10)
    (hr : 1/8 ≤ r) (hr' : r ≤ 63/500) (hg : 0 ≤ g)
    (hf : 3*g ≤ f) (hw : 3*w ≤ f) :
    let θ := 1/2+δ
    let C := 2*(2*δ+u-f+w)
    C < r+u ∧ C < 3*θ+u-1-f-(θ/2+g+r) ∧ C < θ/2-g ∧
    (3/50 ≤ g → C < 0) ∧ r+3/50 < θ/2 := by
  dsimp only
  refine ⟨?_,?_,?_,fun _ => ?_,?_⟩ <;> linarith

theorem squareBadDigit (j : ℕ) (h : j ≤ 3) :
    3*(if j=3 then 2 else if j=1 then 0 else 1) ≤ 3+j := by
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj with rfl|rfl|rfl|rfl <;> decide

theorem threeCost (θ u g f w r : ℚ) :
    3*θ+u-1-f - (θ/2+g+r) - 2*(2*θ-1+u-f+w) =
    1-3*θ/2-u-r+f-2*w-g := by ring

theorem fifthsFailure (δ r : ℚ) (hd : 0 ≤ δ)
    (h : 1/10+δ < r) : basePower δ r < 2*fullCost 1 r δ := by
  unfold basePower fullCost
  linarith

theorem merikoskiGap :
    (1/2000 : ℚ) < 1/200 ∧ (2/39 : ℚ) < 1/10 ∧
    (1/8+1/39-5/8000 : ℚ) < 1/5 ∧ (1/2-2/39 : ℚ) < 3/5 := by norm_num

theorem groupRadii (r : ℚ) (hr : 0 < r) (hs : r ≤ 1/10000) :
    (1/100 : ℚ) < 101/10000 ∧ 101/10000+r < 11/1000 ∧
    (9/200 : ℚ) < 451/10000 ∧ 451/10000+r < 23/500 ∧
    1/8 ≤ 1/8+r ∧ 1/8+r < 63/500 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

end FixedResidueHughes
