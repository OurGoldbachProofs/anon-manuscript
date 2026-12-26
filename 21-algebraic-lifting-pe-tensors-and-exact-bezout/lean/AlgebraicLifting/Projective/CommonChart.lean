import AlgebraicLifting.Projective.FieldTensor
import AlgebraicLifting.Projective.ProjectiveChart
import AlgebraicLifting.Intersection.MultiplicityBKK

/-! # A common affine system for finitely many isolated projective points -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Projective

open MvPolynomial MixedVolume

variable {γ ι β K L S : Type} [Field K] [Field L] [DecidableEq β]

theorem map_blockForm [Fintype γ] (e : K →+* L) (t : γ → β) (a : γ → K) (j : β) :
    MvPolynomial.map e (blockForm t a j) = blockForm t (e ∘ a) j := by
  simp [blockForm]

theorem map_chartSum [Fintype γ] (e : K →+* L) (t : γ → β) (a x : γ → K) (j : β) :
    chartSum t (e ∘ a) (e ∘ x) j = e (chartSum t a x j) := by
  simp [chartSum]

variable [Fintype β] [Fintype ι]

theorem map_chartRows [Algebra K L] (t : β ⊕ ι → β) (a : β ⊕ ι → K)
    (f : ι → MvPolynomial (β ⊕ ι) K) :
    extendRows L (chartRows t f a) = chartRows t
      (fun i => MvPolynomial.map (algebraMap K L) (f i)) (algebraMap K L ∘ a) := by
  funext k
  cases k with
  | inl j => simp [extendRows, chartRows, map_blockForm]
  | inr i => rfl

variable {t : β ⊕ ι → β} {f : ι → MvPolynomial (β ⊕ ι) K} {d : ι → β → ℕ}

/-- Extend the field, then divide by block forms over the new field. -/
theorem chart_over_extension [Algebra K L] {x a : β ⊕ ι → K} {b : β ⊕ ι → L}
    (hf : ∀ i, BlockHomogeneous t (d i) (f i)) (ha : ∀ j, chartSum t a x j = 1)
    (hx : IsIsolatedZero (chartRows t f a) x) (hb : InChart t b (algebraMap K L ∘ x)) :
    let g := fun i => MvPolynomial.map (algebraMap K L) (f i)
    let y := normalize t b (algebraMap K L ∘ x)
    IsIsolatedZero (chartRows t g b) y ∧
      multiplicity (chartRows t f a) x = multiplicity (chartRows t g b) y := by
  intro g y
  let e := algebraMap K L
  let z := e ∘ x
  have hz := isolated_scalar_extension L hx
  have he := multiplicity_scalar_extension L hx
  rw [map_chartRows] at hz he
  have hg (i) : BlockHomogeneous t (d i) (g i) := (hf i).map e
  have hu (j) : chartSum t (e ∘ a) z j = 1 := by
    unfold z
    rw [map_chartSum, ha, map_one]
  have hp : Proportional t z y := by
    intro i k hik
    simp only [y, normalize, rescale, hik, z, e, Function.comp_apply]
    ring
  have hy (i) : eval y (g i) = 0 := by
    have h : eval z (g i) = 0 := hz.1 (.inr i)
    change eval (normalize t b z) (g i) = 0
    rw [normalize, (hg i).eval_rescale, h, mul_zero]
  obtain ⟨hi,hl⟩ := chart_transport hg hp hu (chart_normalize t b z hb) hz hy
  exact ⟨hi, he.symm.trans hl⟩

variable [Fintype S]

/-- The auxiliary linear rows increase the number of affine variables
and equations together. The same degree matrix works for every point. -/
theorem common_chart (L : Type) [Field L] [Algebra K L] [Infinite L]
    (hf : ∀ i, BlockHomogeneous t (d i) (f i))
    (x a : S → β ⊕ ι → K) (ha : ∀ s j, chartSum t (a s) (x s) j = 1)
    (hx : ∀ s, IsIsolatedZero (chartRows t f (a s)) (x s))
    (hd : ∀ s r, Proportional t (x s) (x r) → s = r) :
    ∃ (F : β ⊕ ι → MvPolynomial (β ⊕ ι) L) (y : S → β ⊕ ι → L),
      (∀ i j, blockDegree t j (F i) ≤ (Sum.elim (fun k => Pi.single k 1) d i) j) ∧
      Function.Injective y ∧ (∀ s, IsIsolatedZero F (y s)) ∧
      ∀ s, multiplicity (chartRows t f (a s)) (x s) = multiplicity F (y s) := by
  let e := algebraMap K L
  let z (s) := e ∘ x s
  have hz (s j) : ∃ i, t i = j ∧ z s i ≠ 0 := by
    obtain ⟨i,hi,hn⟩ := admissible (ha s) j
    exact ⟨i,hi,(map_ne_zero e).mpr hn⟩
  obtain ⟨b,hb⟩ := avoidHyperplanes t z hz
  let g i := MvPolynomial.map e (f i)
  let y s := normalize t b (z s)
  have hc (s) := chart_over_extension hf (ha s) (hx s) (b := b) (hb s)
  refine ⟨chartRows t g b, y, ?_, ?_, fun s => (hc s).1, fun s => (hc s).2⟩
  · rintro (j|i) k
    · exact chart_degree t b j k
    exact ((hf i).map e).degree k
  intro s r he
  apply hd
  exact proportional_of_rescale_eq t e _ _ _ _ (fun j => inv_ne_zero (hb s j))
    (fun j => inv_ne_zero (hb r j)) he

end AlgebraicLifting.Projective
