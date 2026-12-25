import Mathlib

/-!
A coordinate flag gives the height of a rational point from below.
Krull's height theorem then supplies a component through the point escaping
a proposed slice. No smoothness assumption is needed.
-/
noncomputable section
namespace AlgebraicLifting.Core

open MvPolynomial Finset
variable {K ι σ : Type} [Field K]

open scoped Classical in
/-- Freeze exactly the coordinates in `s` at their prescribed values. -/
def freezeMap (x : σ → K) (s : Finset σ) : MvPolynomial σ K →+* MvPolynomial σ K :=
  (aeval fun i => if i ∈ s then C (x i) else X i).toRingHom

theorem freezeMap_C (x : σ → K) (s : Finset σ) (c : K) :
    freezeMap x s (C c) = C c := by
  simp [freezeMap]

open scoped Classical in
theorem freezeMap_X (x : σ → K) (s : Finset σ) (i : σ) :
    freezeMap x s (X i) = if i ∈ s then C (x i) else X i := by
  simp [freezeMap]

theorem freezeMap_ker_le (x : σ → K) {s t : Finset σ} (hst : s ⊆ t) :
    RingHom.ker (freezeMap x s) ≤ RingHom.ker (freezeMap x t) := by
  classical
  have e : (freezeMap x t).comp (freezeMap x s) = freezeMap x t := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [freezeMap_C]
    · intro i
      by_cases hi : i ∈ s
      · simp [freezeMap_X, freezeMap_C, hi, hst hi]
      · simp [freezeMap_X, hi]
  intro f hf
  rw [RingHom.mem_ker] at hf ⊢
  rw [← e, RingHom.comp_apply, hf, map_zero]

theorem freezeMap_ker_lt [DecidableEq σ] (x : σ → K) {s : Finset σ} {i : σ} (hi : i ∉ s) :
    RingHom.ker (freezeMap x s) < RingHom.ker (freezeMap x (insert i s)) := by
  refine lt_of_le_not_ge (freezeMap_ker_le x (subset_insert i s)) fun h => ?_
  have hx : X i - C (x i) ∈ RingHom.ker (freezeMap x (insert i s)) := by
    simp [RingHom.mem_ker, freezeMap_X, freezeMap_C]
  have hn := h hx
  simp only [RingHom.mem_ker, map_sub, freezeMap_X, freezeMap_C, hi, ↓reduceIte,
    sub_eq_zero] at hn
  have e := congrArg (totalDegree (R := K)) hn
  simp at e

theorem freezeMap_height (x : σ → K) (s : Finset σ) :
    (s.card : ℕ∞) ≤ (RingHom.ker (freezeMap x s)).height := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    have := RingHom.ker_isPrime (freezeMap x s)
    have := RingHom.ker_isPrime (freezeMap x (insert i s))
    exact (add_le_add_left ih 1).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime (freezeMap_ker_lt x hi))

theorem pointHeight [Fintype σ] (x : σ → K) :
    (Fintype.card σ : ℕ∞) ≤ (RingHom.ker (eval x)).height := by
  classical
  have e : (eval x).comp (freezeMap x univ) = eval x := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [freezeMap_C]
    · intro i
      simp [freezeMap_X]
  rw [← card_univ]
  apply (freezeMap_height x univ).trans
  apply Ideal.height_mono
  intro f hf
  rw [RingHom.mem_ker] at hf ⊢
  rw [← e, RingHom.comp_apply, hf, map_zero]

variable [Fintype ι]

/-- Fewer equations than variables cannot cut out a rational point as a minimal prime. -/
theorem smallerPrimeThroughPoint [Fintype σ] (hcard : Fintype.card ι < Fintype.card σ)
    (f : ι → MvPolynomial σ K) (x : σ → K)
    (h : Ideal.span (Set.range f) ≤ RingHom.ker (eval x)) :
    ∃ P : Ideal (MvPolynomial σ K), P.IsPrime ∧ Ideal.span (Set.range f) ≤ P ∧
      P < RingHom.ker (eval x) := by
  classical
  have := RingHom.ker_isPrime (eval x)
  obtain ⟨P, hP, hle⟩ := Ideal.exists_minimalPrimes_le h
  refine ⟨P, hP.1.1, hP.1.2, lt_of_le_of_ne hle ?_⟩
  intro he
  have hs : (↑(univ.image f) : Set (MvPolynomial σ K)) = Set.range f := by simp
  rw [← hs] at hP
  have hp := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hP
  rw [he] at hp
  have hc := ENat.natCast_le_natCast.mp ((pointHeight x).trans hp)
  exact hcard.not_ge (hc.trans (card_image_le.trans (card_univ.le)))

/-- Through a point isolated in the special fiber of a square system there
is a prime component on which the deformation parameter is nonzero. -/
theorem primeAvoidingParameter (f : ι → MvPolynomial (Option ι) K) (x : Option ι → K)
    (h : Ideal.span (Set.range f) ≤ RingHom.ker (eval x))
    (hi : ∀ P : Ideal (MvPolynomial (Option ι) K), P.IsPrime →
      Ideal.span (Set.range f) ≤ P → P ≤ RingHom.ker (eval x) → X none ∈ P →
      P = RingHom.ker (eval x)) :
    ∃ P : Ideal (MvPolynomial (Option ι) K), P.IsPrime ∧ Ideal.span (Set.range f) ≤ P ∧
      P ≤ RingHom.ker (eval x) ∧ X none ∉ P := by
  obtain ⟨P, hp, hf, hx⟩ := smallerPrimeThroughPoint (by simp) f x h
  exact ⟨P, hp, hf, hx.le, fun hX => hx.ne (hi P hp hf hx.le hX)⟩

end AlgebraicLifting.Core
