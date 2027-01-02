module
public import PrescribedAllQGoldbach.Interfaces
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

@[expose] public section
namespace PrescribedAllQGoldbach
noncomputable section

variable {K : Type} [Field K] [Fintype K]

theorem sumRectangles {A : Datum K} {S : Schedule} {η : ℝ} (h : TestBounds A S η) :
    |block (weighted A S.y S.c) (outside A.n S.t) (outside A.n S.t) -
      block (correction S A) (outside A.n S.t) (outside A.n S.t)| ≤ allowance K + η := by
  unfold block
  rw [← Finset.sum_sub_distrib, ← Finset.sum_fiberwise_of_maps_to h.cover]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h.rectangle).trans h.rounding)

theorem errorBudget {A : Datum K} {S : Schedule} {η : ℝ} (h : TestBounds A S η) :
    |ratio A - 1| ≤ allowance K + 7*η := by
  have e := labelledHalfAndOrigin (weighted A S.y S.c) (low A.n S.t) (grid A.n)
    (Finset.filter_subset _ _) S.c (centred A S.y 0 0)
  have r := abs_le.mp (sumRectangles h)
  have z := abs_le.mp h.singleton
  unfold outside at r z
  rw [abs_le]
  constructor <;> linarith only [e,r.1,r.2,z.1,z.2,
    (abs_le.mp h.unsigned).1,(abs_le.mp h.unsigned).2,
    (abs_le.mp h.zeroMarks).1,(abs_le.mp h.zeroMarks).2,
    (abs_le.mp h.leftStrip).1,(abs_le.mp h.leftStrip).2,
    (abs_le.mp h.rightStrip).1,(abs_le.mp h.rightStrip).2,
    (abs_le.mp h.overlap).1,(abs_le.mp h.overlap).2]

theorem alongSublinear (I : Analytic K) (s : ℕ → Datum K) (hs : sublinear s)
    (b : ℝ) (hb : allowance K < b) :
    ∀ᶠ i in Filter.atTop, |ratio (s i) - 1| < b := by
  filter_upwards [I.tests s hs ((b-allowance K)/8) (by linarith)] with i hi
  obtain ⟨S,hS⟩ := hi
  linarith [errorBudget hS]

theorem uniformMargin (I : Analytic K) (b : ℝ) (hb : allowance K < b) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ A : Datum K, N ≤ A.n →
      (lengthD A : ℝ) ≤ ε*A.n → |ratio A - 1| < b := by
  by_contra! bad
  have step (i : ℕ) := bad (1/((i:ℝ)+1)) (by positivity) i
  choose s hn hd hv using step
  have hs : sublinear s := by
    constructor
    · intro N
      exact Filter.eventually_atTop.mpr ⟨N,fun i hi => hi.trans (hn i)⟩
    · intro ε hε
      obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
      apply Filter.eventually_atTop.mpr
      refine ⟨N,fun i hi => (hd i).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
      have hni : (N:ℝ) ≤ i := by exact_mod_cast hi
      exact ((one_div_lt (by positivity) hε).mpr (by linarith)).le
  obtain ⟨i,hi⟩ := (alongSublinear I s hs b hb).exists
  exact (hv i).not_gt hi

theorem linearThreeFifths (I : Analytic K) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ A : Datum K, N ≤ A.n →
      (lengthD A : ℝ) ≤ ε*A.n → 3/5 * prediction A ≤ (count A : ℝ) := by
  obtain ⟨ε,he,N,h⟩ := uniformMargin I (2/5) (allowanceGap K)
  refine ⟨ε,he,N,fun A hn hd => ?_⟩
  have hr := (abs_lt.mp (h A hn hd)).1
  apply (le_div_iff₀ (I.euler A)).mp
  change 3/5 ≤ ratio A
  linarith

theorem uniformSmallCharacteristic (I : Analytic K) (hc : smallChar K)
    (D : ℕ → ℝ) (hd : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop, D n ≤ δ*n) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ A : Datum K, N ≤ A.n →
      (lengthD A : ℝ) ≤ D A.n → |ratio A - 1| < ε := by
  intro ε he
  obtain ⟨δ,hδ,N,h⟩ := uniformMargin I ε (by rwa [allowanceSmall hc])
  obtain ⟨M,hm⟩ := Filter.eventually_atTop.mp (hd δ hδ)
  exact ⟨max N M,fun A hn ha => h A ((le_max_left _ _).trans hn)
    (ha.trans (hm A.n ((le_max_right _ _).trans hn)))⟩

end
end PrescribedAllQGoldbach
