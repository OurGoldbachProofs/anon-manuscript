import Char2Symplectic.Transfer.Principal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Laurent
open Matrix Universal.Frequency
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

/-- Supplement the image using the complement of a principal basis.
The projector H kills the image and fixes the supplement. -/
theorem supplement (U : Matrix I I K) (hu : Uᵀ = U) :
    ∃ (H : Matrix I I K) (d : I → K), H * U = 0 ∧ (U + H * diagonal d).det ≠ 0 := by
  obtain ⟨P,hp,he⟩ := Transfer.principal U hu
  let e := (Subtype.val : ↥P → I)
  let d := fun i => if i ∈ P then (0 : K) else 1
  let D := diagonal d
  have aux (v w : I → K) (h : U *ᵥ v + D *ᵥ w = 0) : U *ᵥ v = 0 := by
    apply Pencil.principalKernel U e he (by rw [Fintype.card_coe,hp])
    intro i
    simpa only [Pi.add_apply,D,mulVec_diagonal,d,e,ite_eq_left i.property,
      zero_mul,add_zero,Pi.zero_apply] using congrFun h (e i)
  have ker (v : I → K) (h : (U + D) *ᵥ v = 0) : v = 0 := by
    rw [add_mulVec] at h
    have h0 := aux v v h
    rw [h0,zero_add] at h
    have eq : v = ∑ i : ↥P, v (e i) • Pi.single (e i) (1 : K) := by
      funext j
      rw [Finset.sum_apply]
      by_cases hj : j ∈ P
      · rw [Finset.sum_eq_single (⟨j,hj⟩ : ↥P)]
        · simp [e]
        · intro k _ hk
          have hn : j ≠ e k := fun a => hk (Subtype.ext a.symm)
          simp [hn]
        · simp
      · have hz : v j = 0 := by simpa [D,mulVec_diagonal,d,hj] using congrFun h j
        rw [hz]
        symm
        apply Finset.sum_eq_zero
        intro i _
        have hn : j ≠ e i := fun a => hj (a.symm ▸ i.property)
        simp [hn]
    have ht : U.submatrix e e *ᵥ (v ∘ e) = 0 := by
      have hs := congrArg (fun z => U *ᵥ z) eq
      rw [h0,mulVec_sum] at hs
      funext i
      simpa only [mulVec_smul,mulVec_single_one,Finset.sum_apply,Pi.smul_apply,
        smul_eq_mul,Matrix.col_apply,mul_comm,Pi.zero_apply,mulVec,dotProduct,
        submatrix_apply,Function.comp_apply] using congrFun hs.symm (e i)
    have hz := mulVec_injective_of_det_ne_zero he (ht.trans (mulVec_zero _).symm)
    conv_lhs => rw [eq]
    apply Finset.sum_eq_zero
    intro i _
    rw [show v (e i) = 0 from congrFun hz i,zero_smul]
  have hi : IsUnit (U + D).det := by
    rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
    exact fun a b h => sub_eq_zero.mp (ker _ (by rw [mulVec_sub,h,sub_self]))
  let H := 1 - U * (U+D)⁻¹
  have hhu : H * U = 0 := by
    ext i j
    let v := U.col j
    let w := (U+D)⁻¹ *ᵥ v
    have hw : (U+D) *ᵥ w = v := by
      rw [show w = _ from rfl,mulVec_mulVec,mul_nonsing_inv _ hi,one_mulVec]
    have hz := aux (w - Pi.single j 1) w (by
      rw [mulVec_sub,mulVec_single_one,sub_add_eq_add_sub,← add_mulVec,hw,sub_self])
    rw [mulVec_sub,mulVec_single_one,sub_eq_zero] at hz
    have hh : H *ᵥ v = 0 := by
      rw [show H = _ from rfl,sub_mulVec,one_mulVec,← mulVec_mulVec,show U *ᵥ w = v from hz,sub_self]
    exact congrFun hh i
  have hhd : H * D = D := by
    have hh : H * (U+D) = D := by
      rw [show H = _ from rfl,sub_mul,one_mul,Matrix.mul_assoc,
        nonsing_inv_mul _ hi,Matrix.mul_one,add_sub_cancel_left]
    rwa [mul_add,hhu,zero_add] at hh
  refine ⟨H,d,hhu,?_⟩
  change (U + H * D).det ≠ 0
  rw [hhd]
  exact hi.ne_zero

abbrev Parameters (I K : Type) [Field K] := FractionRing (MvPolynomial I K)

def coordinates (I K : Type) [Field K] :=
  algebraMap (MvPolynomial I K) (Parameters I K)

def includeBase (I K : Type) [Field K] : K →+* Parameters I K :=
  (coordinates I K).comp MvPolynomial.C

def weights (I K : Type) [DecidableEq I] [Field K] : Matrix I I (Parameters I K) :=
  diagonal (coordinates I K ∘ MvPolynomial.X)

/-- A single diagonal works at every residue, with point-dependent row elimination. -/
theorem generic (U : Matrix I I K) (hu : Uᵀ = U) :
    let A := (includeBase I K).mapMatrix U
    ∃ H, H * A = 0 ∧ (A + H * weights I K).det ≠ 0 := by
  intro A
  obtain ⟨H,d,hz,he⟩ := supplement U hu
  let f := includeBase I K
  refine ⟨f.mapMatrix H,by rw [show A = f.mapMatrix U from rfl,← map_mul,hz,map_zero],?_⟩
  let V := MvPolynomial.C.mapMatrix U +
    MvPolynomial.C.mapMatrix H * diagonal (MvPolynomial.X : I → MvPolynomial I K)
  have spec : (MvPolynomial.eval d).mapMatrix V = U + H * diagonal d := by
    ext i j
    simp [V,mul_diagonal]
  have top : (coordinates I K).mapMatrix V = A + f.mapMatrix H * weights I K := by
    ext i j
    simp [V,mul_diagonal,A,f,includeBase,weights]
  rw [← top, ← RingHom.map_det, coordinates, map_ne_zero_iff _ (IsFractionRing.injective _ _)]
  intro h
  apply he
  rw [← spec, ← RingHom.map_det,h,map_zero]

end Char2Symplectic.Laurent
