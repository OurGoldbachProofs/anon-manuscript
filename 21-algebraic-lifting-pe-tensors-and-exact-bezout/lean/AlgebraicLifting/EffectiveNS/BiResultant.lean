import AlgebraicLifting.EffectiveNS.BiGenerator
import AlgebraicLifting.EffectiveNS.BiSpecialize

/-! The common-zero criterion for arbitrary bidegrees on two projective lines. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.EffectiveNS.Biprojective

open MvPolynomial Finset MixedVolume Projective ProjectiveEq

variable {d : Degrees} {K R : Type} [Field K] [CommRing R]

/-- Integral universal resultant criterion, with no restriction on the
characteristic, leading coefficients or dimension of the zero set. -/
theorem resultant_iff [IsAlgClosed K] (hd : Meets d) (c : Index d → K) :
    spec c (resultant d hd) = 0 ↔
      ∃ x : Coord → K, Admissible x ∧ ∀ i, value c i x = 0 := by
  constructor
  · exact fun h => of_incidence_ker _ (resultant_ker hd c h)
  rintro ⟨x,hx,hz⟩
  exact resultant_zero hd c hx hz

def exponent (d : Degrees) (i : Fin 3) (e : Slot d i) : Coord →₀ ℕ :=
  Finsupp.single (.inl 0) (d i 0 - e.1.val) + Finsupp.single (.inr 0) e.1.val +
    Finsupp.single (.inl 1) (d i 1 - e.2.val) + Finsupp.single (.inr 1) e.2.val

theorem exponent_injective (d : Degrees) (i : Fin 3) : Function.Injective (exponent d i) := by
  intro e f he
  apply Prod.ext <;> apply Fin.ext
  · simpa [exponent,Finsupp.single_apply] using DFunLike.congr_fun he (.inr 0)
  simpa [exponent,Finsupp.single_apply] using DFunLike.congr_fun he (.inr 1)

theorem block_weight (m : Coord →₀ ℕ) (j : Fin 2) :
    Finsupp.weight (blockWeight (Sum.elim id id) j) m = m (.inl j) + m (.inr j) := by
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp),Fintype.sum_sum_type]
  fin_cases j <;> simp [blockWeight]

theorem exponent_of_weight {m : Coord →₀ ℕ} {i : Fin 3}
    (hm : ∀ j, Finsupp.weight (blockWeight (Sum.elim id id) j) m = d i j) :
    ∃ e, exponent d i e = m := by
  simp only [block_weight] at hm
  have h₀ := hm 0
  have h₁ := hm 1
  refine ⟨(⟨m (.inr 0),by omega⟩,⟨m (.inr 1),by omega⟩),?_⟩
  ext a
  cases a with
  | inl j =>
    fin_cases j <;> simp [exponent] <;> omega
  | inr j =>
    fin_cases j <;> simp [exponent]

def coefficients (d : Degrees) (f : Fin 3 → MvPolynomial Coord R) (a : Index d) : R :=
  (f a.1).coeff (exponent d a.1 a.2)

theorem form_sum (c : Index d → R) (i : Fin 3) :
    form c i = ∑ e : Slot d i, monomial (exponent d i e) (c ⟨i,e⟩) := by
  simp only [form,value,Function.comp_apply,term,X_pow_eq_monomial,
    monomial_mul_monomial,C_mul_monomial,mul_one,exponent]

theorem form_coefficients {f : Fin 3 → MvPolynomial Coord K}
    (hf : ∀ i, BlockHomogeneous (Sum.elim id id) (d i) (f i)) (i : Fin 3) :
    form (coefficients d f) i = f i := by
  rw [form_sum]
  have hs : (f i).support ⊆ univ.image (exponent d i) := by
    intro m hm
    obtain ⟨e,he⟩ := exponent_of_weight (d := d) (i := i)
      (m := m) (fun j => hf i j (mem_support_iff.mp hm))
    exact mem_image.mpr ⟨e,mem_univ _,he⟩
  have he := sum_subset (f := fun m => monomial m ((f i).coeff m)) hs
    (fun m _ hn => by simp [notMem_support_iff.mp hn])
  rw [sum_image (exponent_injective d i).injOn] at he
  exact he.symm.trans (f i).as_sum.symm

/-- Direct interface for an arbitrary triple of bihomogeneous polynomials. -/
theorem bihomogeneous_resultant_iff [IsAlgClosed K] (hd : Meets d)
    {f : Fin 3 → MvPolynomial Coord K}
    (hf : ∀ i, BlockHomogeneous (Sum.elim id id) (d i) (f i)) :
    spec (coefficients d f) (resultant d hd) = 0 ↔
      ∃ x : Coord → K, (∀ j, ∃ i, Sum.elim id id i = j ∧ x i ≠ 0) ∧
        ∀ i, eval x (f i) = 0 := by
  rw [resultant_iff]
  refine exists_congr fun x => and_congr_right fun _ => forall_congr' fun i => ?_
  rw [← eval_form,form_coefficients hf]

end AlgebraicLifting.EffectiveNS.Biprojective
