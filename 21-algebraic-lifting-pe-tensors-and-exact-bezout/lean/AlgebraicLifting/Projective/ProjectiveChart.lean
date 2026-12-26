import AlgebraicLifting.Projective.ChartChange

/-! # Arbitrary representatives and standard open charts -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Projective

open MvPolynomial MixedVolume

variable {γ ι β K : Type} [Field K] [DecidableEq β] [Fintype γ] {t : γ → β}

/-- The product of the principal open sets specified by linear forms. -/
def InChart (t : γ → β) (a x : γ → K) : Prop := ∀ j, chartSum t a x j ≠ 0

def normalize (t : γ → β) (a x : γ → K) : γ → K :=
  rescale t (fun j => (chartSum t a x j)⁻¹) x

theorem normalize_proportional {x y : γ → K} (a b : γ → K) (h : Proportional t x y) :
    Proportional t (normalize t a x) (normalize t b y) := by
  intro i k hik
  simp only [normalize, rescale, hik]
  rw [mul_mul_mul_comm, h i k hik, mul_mul_mul_comm]

theorem proportional_of_normalize_eq {a b x y : γ → K} (ha : InChart t a x) (hb : InChart t b y)
    (h : normalize t a x = normalize t b y) : Proportional t x y :=
  proportional_of_rescale_eq t (RingHom.id K) x y _ _
    (fun j => inv_ne_zero (ha j)) (fun j => inv_ne_zero (hb j)) h

theorem proportional_eval_zero [Fintype β] {x y a b : γ → K}
    {p : MvPolynomial γ K} {d : β → ℕ}
    (hf : BlockHomogeneous t d p) (h : Proportional t x y)
    (ha : InChart t a x)
    (hz : eval (normalize t a x) p = 0) : eval (normalize t b y) p = 0 := by
  have h' := normalize_proportional a b h
  have he : normalize t b y =
      rescale t (chartSum t a (normalize t b y)) (normalize t a x) := by
    funext i
    have hi := proportional_form h' a i
    rw [show chartSum t a (normalize t a x) (t i) = 1 from
      chart_normalize t a x ha _, one_mul] at hi
    exact hi.symm
  rw [he, hf.eval_rescale, hz, mul_zero]

/-- Standard charts select one nonzero coordinate in each block. -/
def standardForm [DecidableEq γ] (t : γ → β) (k : β → γ) (i : γ) : K :=
  if i = k (t i) then 1 else 0

theorem standardSum [DecidableEq γ] {k : β → γ} (hk : ∀ j, t (k j) = j)
    (x : γ → K) (j : β) : chartSum t (standardForm t k) x j = x (k j) := by
  rw [chartSum, Finset.sum_eq_single (k j)]
  · simp [blockWeight, hk, standardForm]
  · intro i _ hi
    by_cases he : t i = j
    · simp [standardForm, he, hi]
    simp [blockWeight, he]
  · simp

theorem standard_open [DecidableEq γ] {k : β → γ} (hk : ∀ j, t (k j) = j)
    (x : γ → K) : InChart t (standardForm t k) x ↔ ∀ j, x (k j) ≠ 0 := by
  simp only [InChart, standardSum hk]

variable [Fintype β] [Fintype ι]
  {τ : ι → β} {f : ι → MvPolynomial (β ⊕ ι) K} {d : ι → β → ℕ}
  {a b x y : β ⊕ ι → K}

/-- Isolation in a chosen chart, including the condition that the chart contains the point. -/
def IsIsolatedIn (τ : ι → β) (f : ι → MvPolynomial (β ⊕ ι) K) (x a : β ⊕ ι → K) : Prop :=
  InChart (Sum.elim id τ) a x ∧ IsIsolatedZero (chartRows (Sum.elim id τ) f a)
    (normalize (Sum.elim id τ) a x)

/-- Local length using the specified chart. Use at an isolated point in this chart. -/
def projMultiplicity (τ : ι → β) (f : ι → MvPolynomial (β ⊕ ι) K)
    (x a : β ⊕ ι → K) : ℕ :=
  multiplicity (chartRows (Sum.elim id τ) f a) (normalize (Sum.elim id τ) a x)

/-- Change both the representative and the chart at once. -/
theorem change_chart (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i))
    (h : Proportional (Sum.elim id τ) x y) (hx : IsIsolatedIn τ f x a)
    (hb : InChart (Sum.elim id τ) b y) :
    IsIsolatedIn τ f y b ∧ projMultiplicity τ f x a = projMultiplicity τ f y b := by
  have hy (i) : eval (normalize (Sum.elim id τ) b y) (f i) = 0 :=
    proportional_eval_zero (hf i) h hx.1 (hx.2.1 (.inr i))
  obtain ⟨hi,he⟩ := chart_transport hf (normalize_proportional a b h)
    (chart_normalize _ a x hx.1) (chart_normalize _ b y hb) hx.2 hy
  exact ⟨⟨hb,hi⟩,he⟩

theorem projMultiplicity_independent (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i))
    (hx : IsIsolatedIn τ f x a) (hb : InChart (Sum.elim id τ) b x) :
    projMultiplicity τ f x a = projMultiplicity τ f x b :=
  (change_chart hf (fun i j _ => mul_comm (x i) (x j)) hx hb).2

end AlgebraicLifting.Projective
