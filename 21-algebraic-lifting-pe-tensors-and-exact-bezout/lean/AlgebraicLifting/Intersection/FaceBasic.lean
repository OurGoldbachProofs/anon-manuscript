import AlgebraicLifting.MixedVolume.Slices

/-! # Exposed faces and Bernstein's condition

Faces are computed on the prescribed polytopes. In particular a face that
misses the entire support gives the zero polynomial. -/
noncomputable section
namespace AlgebraicLifting.Intersection
open MvPolynomial MixedVolume

variable {ι K : Type} [Field K]

def TorusZero (f : ι → MvPolynomial ι K) (x : ι → K) : Prop :=
  (∀ j, x j ≠ 0) ∧ ∀ i, eval x (f i) = 0

variable [Fintype ι]

def heightAt (w : ι → ℤ) (x : ι → ℝ) : ℝ := ∑ j, (w j : ℝ) * x j

def lowerFace (P : MixedVolume.Poly ι) (w : ι → ℤ) : Set (ι → ℝ) :=
  {x ∈ P.body | ∀ y ∈ P.body, heightAt w x ≤ heightAt w y}

open scoped Classical in
def initialForm (P : MixedVolume.Poly ι) (w : ι → ℤ) (p : MvPolynomial ι K) : MvPolynomial ι K :=
  ∑ e ∈ p.support.filter (fun e : ι →₀ ℕ => embed e ∈ lowerFace P w),
    monomial e (p.coeff e)

def BernsteinCondition (P : ι → MixedVolume.Poly ι) (f : ι → MvPolynomial ι K) : Prop :=
  ∀ w : ι → ℤ, w ≠ 0 → ∀ x, ¬ TorusZero (fun i => initialForm (P i) w (f i)) x

open scoped Classical in
theorem coeff_initialForm (P : MixedVolume.Poly ι) (w : ι → ℤ) (p : MvPolynomial ι K) (e : ι →₀ ℕ) :
    (initialForm P w p).coeff e = if embed e ∈ lowerFace P w then p.coeff e else 0 := by
  unfold initialForm
  rw [coeff_sum]
  by_cases he : e ∈ p.support
  · simp [coeff_monomial, he]
  simp [coeff_monomial, he, notMem_support_iff.mp he]

theorem mem_support_initialForm (P : MixedVolume.Poly ι) (w : ι → ℤ)
    (p : MvPolynomial ι K) (e : ι →₀ ℕ) :
    e ∈ (initialForm P w p).support ↔ e ∈ p.support ∧ embed e ∈ lowerFace P w := by
  classical
  by_cases he : embed e ∈ lowerFace P w <;> simp [mem_support_iff, coeff_initialForm, he]

theorem initialForm_mem (P : MixedVolume.Poly ι) (w : ι → ℤ) (p : MvPolynomial ι K) :
    initialForm P w p ∈ slice K (lowerFace P w) :=
  mem_slice.mpr fun e he => ((mem_support_initialForm P w p e).mp he).2

theorem initialForm_of_singleton (P : MixedVolume.Poly ι) (w : ι → ℤ) (p : MvPolynomial ι K)
    (e : ι →₀ ℕ) (h : lowerFace P w = {embed e}) :
    initialForm P w p = monomial e (p.coeff e) := by
  classical
  have hinj (d : ι →₀ ℕ) : embed d = embed e ↔ d = e := by
    constructor
    · intro he
      ext j
      exact Nat.cast_injective (R := ℝ) (congrFun he j)
    exact fun he => he ▸ rfl
  ext d
  by_cases hd : d = e
  · subst d; simp [coeff_initialForm,h]
  simp [coeff_initialForm, h, hinj, coeff_monomial, hd, Ne.symm hd]

theorem initialForm_zero_weight (P : MixedVolume.Poly ι) (p : MvPolynomial ι K)
    (hp : p ∈ slice K P.body) : initialForm P 0 p = p := by
  classical
  ext e
  rw [coeff_initialForm]
  by_cases he : e ∈ p.support
  · simp [lowerFace, heightAt, mem_slice.mp hp e he]
  simp [notMem_support_iff.mp he]

end AlgebraicLifting.Intersection
