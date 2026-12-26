import AlgebraicLifting.MultiResultant.Generator
import AlgebraicLifting.MultiResultant.Specialize

/-! The common-zero criterion for arbitrary finite products of projective spaces. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResultant

open MvPolynomial Finset MixedVolume Projective ProjectiveEq

variable {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
  {τ : ι → β} {d : Option ι → β → ℕ}
variable {K R : Type} [Field K] [CommRing R]

/-- Integral universal resultant criterion, with no restriction on the
characteristic, leading coefficients or dimension of the zero set. -/
theorem resultant_iff [IsAlgClosed K] (hd : Meets τ d) (c : Index τ d → K) :
    spec c (resultant τ d hd) = 0 ↔
      ∃ x : β ⊕ ι → K, Admissible τ x ∧ ∀ i, value c i x = 0 := by
  constructor
  · exact fun h => of_incidence_ker _ (resultant_ker hd c h)
  rintro ⟨x,hx,hz⟩
  exact resultant_zero hd c hx hz

def coefficients (τ : ι → β) (d : Option ι → β → ℕ)
    (f : Option ι → MvPolynomial (β ⊕ ι) R) (a : Index τ d) : R :=
  (f a.1).coeff a.2.val

theorem form_coefficients {f : Option ι → MvPolynomial (β ⊕ ι) K}
    (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i)) (i : Option ι) :
    form (coefficients τ d f) i = f i := by
  classical
  have hs : (f i).support ⊆ univ.image (Subtype.val : Slot τ d i → (β ⊕ ι) →₀ ℕ) := by
    intro m hm
    exact mem_image.mpr ⟨⟨m,fun j => hf i j (mem_support_iff.mp hm)⟩,mem_univ _,rfl⟩
  have he := sum_subset (f := fun m => monomial m ((f i).coeff m)) hs
    (fun m _ hn => by simp [notMem_support_iff.mp hn])
  rw [sum_image Subtype.val_injective.injOn] at he
  exact he.symm.trans (f i).as_sum.symm

/-- Direct interface for arbitrary multihomogeneous polynomials. -/
theorem multiprojective_resultant_iff [IsAlgClosed K] (hd : Meets τ d)
    {f : Option ι → MvPolynomial (β ⊕ ι) K}
    (hf : ∀ i, BlockHomogeneous (Sum.elim id τ) (d i) (f i)) :
    spec (coefficients τ d f) (resultant τ d hd) = 0 ↔
      ∃ x : β ⊕ ι → K, (∀ j, ∃ i, Sum.elim id τ i = j ∧ x i ≠ 0) ∧
        ∀ i, eval x (f i) = 0 := by
  rw [resultant_iff]
  refine exists_congr fun x => and_congr_right fun _ => forall_congr' fun i => ?_
  rw [← eval_form,form_coefficients hf]

end AlgebraicLifting.MultiResultant
