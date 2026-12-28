import ZariskiCancellationCharZeroDimThree.ZczATranscendence
import ZariskiCancellationCharZeroDimThree.ZczAExpansion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k : Type*} [Field k] {A : Type*} [CommRing A] [IsDomain A] [Algebra k A]
variable {σ : Type*} {ι : A →ₐ[k] MvPolynomial σ k}

/-- In a polynomial subalgebra the existence of one principal rational point
with nonzero ideal forces a single polynomial generator. -/
theorem aeh_parameter_bijective (hi : Function.Injective ι) (v : A →ₐ[k] k)
    {u : A} (hu : u ≠ 0) (hv : v u = 0) (hdiv : ∀ a : A, v a = 0 → u ∣ a) :
    Function.Bijective (Polynomial.aeval (R := k) u) :=
  ⟨aeh_parameter_injective v hu hv, aeh_parameter_surjective hi v hu hv hdiv⟩

/-- The inverse to evaluation has a uniform degree bound and takes the chosen
parameter to the indeterminate. -/
theorem aeh_bounded_coordinate (hi : Function.Injective ι) (v : A →ₐ[k] k)
    {u : A} (hu : u ≠ 0) (hv : v u = 0) (hdiv : ∀ a : A, v a = 0 → u ∣ a) :
    ∃ E : A ≃ₐ[k] Polynomial k, E u = Polynomial.X ∧
      (∀ p, E.symm p = Polynomial.aeval u p) ∧
      ∀ a, (E a).natDegree ≤ (ι a).totalDegree := by
  let F := AlgEquiv.ofBijective (Polynomial.aeval u) (aeh_parameter_bijective hi v hu hv hdiv)
  refine ⟨F.symm, ?_, fun _ => rfl, ?_⟩
  · exact F.symm_apply_eq.mpr (Polynomial.aeval_X u).symm
  · intro a
    obtain ⟨p, hp, hn⟩ := aeh_expansion hi v hu hv hdiv a
    have he : F.symm a = p := F.symm_apply_eq.mpr hp.symm
    rwa [he]

end ZariskiCancellationCharZeroDimThree
