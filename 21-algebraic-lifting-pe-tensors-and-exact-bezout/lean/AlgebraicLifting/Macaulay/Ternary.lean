import AlgebraicLifting.Macaulay.Matrix
import AlgebraicLifting.Resultants.Reduced

/-! Agreement with the ternary normalization at the level of integral polynomials. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Macaulay
open MvPolynomial Finset Matrix
variable {d : Fin 3 → ℕ} {R : Type*} [CommRing R]

theorem ternary_critical (hd : ∀ i, 0 < d i) : critical d = Resultants.critical d := by
  have := hd 0
  have := hd 1
  have := hd 2
  rw [critical,Fin.sum_univ_three,Resultants.critical]
  omega

def ternaryRows (hd : ∀ i, 0 < d i) : Resultants.Rows d ≃ Rows d where
  toFun s := ⟨s.val,mem_layers.mpr ((Resultants.layer_degree s).trans (ternary_critical hd).symm)⟩
  invFun s := ⟨s.val,Resultants.mem_layers.mpr ((layer_degree s).trans (ternary_critical hd))⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem ternary_tag (hd : ∀ i, 0 < d i) (s : Resultants.Rows d) :
    first 1 (ternaryRows hd s) = Resultants.tag s := by
  apply le_antisymm
  · exact first_le 1 (hit.mpr (Resultants.tag_le s))
  have ht := hit.mp (first_mem 1 (ternaryRows hd s))
  generalize first 1 (ternaryRows hd s) = i at ht ⊢
  change d i ≤ s.val i at ht
  rw [Resultants.tag]
  fin_cases i <;> split_ifs <;> first | contradiction | decide

theorem ternary_matrix (hd : ∀ i, 0 < d i) (f : Fin 3 → Form 3 R) :
    (macaulayMatrix d f).submatrix (ternaryRows hd) (ternaryRows hd) =
      Resultants.macaulayMatrix d f := by
  ext s t
  rw [submatrix_apply,macaulayMatrix,matrixFor,of_apply,ternary_tag hd,
    Resultants.macaulayMatrix,submatrix_apply,Resultants.pivot,id_eq,Resultants.fullMatrix_place]
  rfl

theorem ternary_det (hd : ∀ i, 0 < d i) (f : Fin 3 → Form 3 R) :
    (macaulayMatrix d f).det = (Resultants.macaulayMatrix d f).det := by
  rw [← ternary_matrix hd,det_submatrix_equiv_self]

theorem ternary_nonreduced (hd : ∀ i, 0 < d i) (s : Resultants.Rows d) :
    nonreduced (ternaryRows hd s) ↔ Resultants.nonreduced s :=
  nonreduced_iff _

def ternaryOverlap (hd : ∀ i, 0 < d i) :
    Resultants.Relations d ≃ {s : Rows d // nonreduced s} :=
  Equiv.ofBijective
    (fun u => ⟨ternaryRows hd (Resultants.overlap u),
      (ternary_nonreduced hd _).mpr (Resultants.overlap_nonreduced u)⟩) (by
    constructor
    · intro s t he
      exact Resultants.overlap_injective hd ((ternaryRows hd).injective (congrArg Subtype.val he))
    rintro ⟨s,hs⟩
    have h' : Resultants.nonreduced ((ternaryRows hd).symm s) :=
      (ternary_nonreduced hd _).mp (by rw [Equiv.apply_symm_apply]; exact hs)
    obtain ⟨t,ht⟩ := Resultants.nonreduced_iff.mp h'
    exact ⟨t,Subtype.ext ((congrArg (ternaryRows hd) ht).trans ((ternaryRows hd).apply_symm_apply s))⟩)

theorem ternary_minor (hd : ∀ i, 0 < d i) (f : Fin 3 → Form 3 R) :
    (macaulayMinor d f).det = (Resultants.macaulayMinor d f).det := by
  rw [← det_submatrix_equiv_self (ternaryOverlap hd) (macaulayMinor d f),
    show Resultants.macaulayMinor d f = (Resultants.macaulayMatrix d f).submatrix
      Resultants.overlap Resultants.overlap from rfl,← ternary_matrix hd]
  rfl

/-- The two universally normalized polynomials agree before specialization,
including at coefficients where both determinants vanish. -/
theorem ternary_universal (hd : ∀ i, 0 < d i) {P : CoefRing d}
    (hP : (macaulayMatrix d (genericForm d)).det = (macaulayMinor d (genericForm d)).det * P) :
    P = Resultants.universalRes d hd := by
  rw [ternary_det hd,ternary_minor hd] at hP
  have hr := Resultants.macaulay_quotient hd
  apply mul_left_cancel₀ hr.1
  exact hP.symm.trans hr.2

theorem quotient_ternary (hd : ∀ i, 0 < d i) {P : CoefRing d}
    (hP : (macaulayMatrix d (genericForm d)).det = (macaulayMinor d (genericForm d)).det * P)
    (f : Fin 3 → Form 3 R) :
    specialize d f P = Resultants.macaulayRes d hd f := by
  rw [ternary_universal hd hP]
  rfl

end AlgebraicLifting.Macaulay
