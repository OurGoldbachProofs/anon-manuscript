module
public import InterlacingAndEntropy.EntropyMixedExpectation
public import InterlacingAndEntropy.StabilityCone

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Mixed
open Finset Matrix


open scoped ComplexOrder
variable {V E Ω : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype Ω]

/-- Marginals may contain atoms of weight zero. -/
theorem expectation_formula (e : Fin (Fintype.card E) ≃ E) (w : E → Ω → ℂ)
    (v : E → Ω → V → ℂ) (hw : ∀ j, ∑ i, w j i = 1) (M : Matrix V V ℂ) :
    mixed (List.ofFn fun j => mean (w (e j)) (v (e j))) M =
      ∑ f : E → Ω, (∏ j, w j (f j)) *
        (M - ∑ j, vecMulVec (v j (f j)) (star (v j (f j)))).det := by
  rw [independent (fun j => w (e j)) (fun j => v (e j)) (fun j => hw (e j))]
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl Ω)) _ _ fun f => ?_
  conv_rhs =>
    lhs
    rw [← e.prod_comp]
  simp only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.symm_apply_apply,
    Equiv.refl_apply]
  congr 3
  rw [← e.sum_comp]
  simp

omit [Fintype V] [DecidableEq V] in
theorem mean_psd (w : Ω → ℝ) (v : Ω → V → ℂ) (h : ∀ i, 0 ≤ w i) :
    (mean (fun i => (w i : ℂ)) v).PosSemidef := by
  apply posSemidef_sum
  intro i _
  exact (posSemidef_vecMulVec_self_star _).smul (Complex.nonneg_iff.mpr ⟨h i, rfl⟩)

theorem expectation_ne (w : E → Ω → ℝ) (v : E → Ω → V → ℂ)
    (hp : ∀ j i, 0 ≤ w j i) (hw : ∀ j, ∑ i, w j i = 1)
    {M : Matrix V V ℂ} (hm : Above M) :
    (∑ f : E → Ω, (∏ j, (w j (f j) : ℂ)) *
        (M - ∑ j, vecMulVec (v j (f j)) (star (v j (f j)))).det) ≠ 0 := by
  let e := (Fintype.equivFin E).symm
  rw [← expectation_formula e (fun j i => (w j i : ℂ)) v
    (fun j => by rw [← Complex.ofReal_sum, hw, Complex.ofReal_one])]
  refine mixed_ne _ ?_ hm
  intro A ha
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
  exact mean_psd _ _ (hp (e j))

end InterlacingAndEntropy.Mixed
