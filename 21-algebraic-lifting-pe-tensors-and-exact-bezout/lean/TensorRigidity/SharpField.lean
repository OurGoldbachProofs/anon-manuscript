import TensorRigidity.SeparateProjection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace TensorRigidity.Sharp

open Matrix Finset

open MvPolynomial TrivSqZeroExt

/-- One common left compression works for a finite list of injective matrices. -/
theorem compress_rows {F E m r : Type} [Field F] [Infinite F]
    [Fintype E] [Fintype m] [Fintype r] [DecidableEq m]
    (A : E → Matrix r m F) (ha : ∀ t x, A t *ᵥ x = 0 → x = 0) :
    ∃ P : Matrix m r F, ∀ t, (P * A t).det ≠ 0 := by
  classical
  let X₀ : Matrix m r (MvPolynomial (m × r) F) := Matrix.of fun i j => X (i,j)
  let G : E → Matrix m m (MvPolynomial (m × r) F) := fun t =>
    Matrix.of fun i j => ∑ k, X₀ i k * C (A t k j)
  let f := fun t => (G t).det
  have hev (t : E) (x : m × r → F) :
      eval x (f t) = ((Matrix.of fun i j => x (i,j)) * A t).det := by
    unfold f
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    apply congrArg Matrix.det
    ext i j
    simp [G,X₀,Matrix.mul_apply]
  have hf (t : E) : f t ≠ 0 := by
    have hi : Function.Injective (A t).mulVec := by
      intro x y h
      exact sub_eq_zero.mp (ha t _ (by rw [mulVec_sub, h, sub_self]))
    obtain ⟨P,hP⟩ := Separate.matrix_left_inverse _ (mulVec_injective_iff.mp hi)
    have e := hev t (fun x => P x.1 x.2)
    change _ = (P * A t).det at e
    intro h
    rw [h, map_zero, hP, det_one] at e
    exact zero_ne_one e
  have h : ∃ x, eval x (∏ t, f t) ≠ 0 := by
    by_contra! h
    exact (prod_ne_zero_iff.mpr fun t _ => hf t)
      (MvPolynomial.funext fun x => (h x).trans (map_zero _).symm)
  obtain ⟨x,hx⟩ := h
  rw [map_prod] at hx
  refine ⟨Matrix.of fun i j => x (i,j), fun t => ?_⟩
  rw [← hev]
  exact prod_ne_zero_iff.mp hx t (mem_univ t)

open scoped nonZeroDivisors

/-- Differentiate the generic column by lifting evaluations to dual numbers. -/
theorem generic_column (K n : Type) [Field K] [DecidableEq n]
    (F : Type) [Field F] [Algebra K F] [Algebra (MvPolynomial (Option n) K) F]
    [IsScalarTower K (MvPolynomial (Option n) K) F]
    [IsFractionRing (MvPolynomial (Option n) K) F] :
    ∃ (D : n → Derivation K F F) (c : n → F),
      ∀ j k, D j (c k) = if j = k then 1 else 0 := by
  let R := MvPolynomial (Option n) K
  let g := IsScalarTower.toAlgHom K R F
  let c := fun j : n => g (X (some j))
  suffices ∀ j : n, ∃ D : Derivation K F F, ∀ k, D (c k) = if j = k then 1 else 0 by
    choose D hD using this
    exact ⟨D,c,hD⟩
  intro j
  let u : Option n → TrivSqZeroExt F F :=
    fun k => ⟨g (X k), if some j = k then 1 else 0⟩
  let f : R →ₐ[K] TrivSqZeroExt F F := aeval u
  have hfst : (fstHom K F F).comp f = g := by
    apply MvPolynomial.algHom_ext
    intro k
    rw [AlgHom.comp_apply, fstHom_apply]
    change (aeval u (X k : MvPolynomial (Option n) K)).fst = _
    rw [aeval_X]
    rfl
  have hu (y : R⁰) : IsUnit (f y.val) := by
    rw [isUnit_iff_isUnit_fst, ← fstHom_apply K, ← AlgHom.comp_apply, hfst, isUnit_iff_ne_zero]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors y.property
  let l : F →ₐ[K] TrivSqZeroExt F F := IsLocalization.liftAlgHom hu
  have hl (a : R) : l (g a) = f a := IsLocalization.lift_eq hu a
  have hr : (fstHom K F F).comp l = AlgHom.id K F := by
    apply IsLocalization.algHom_ext R⁰
    apply DFunLike.ext
    intro a
    change (l (g a)).fst = g a
    rw [hl]
    exact DFunLike.congr_fun hfst a
  have h₀ (a : F) : (l a).fst = a := DFunLike.congr_fun hr a
  let D : Derivation K F F :=
    { toFun := fun x => (l x).snd
      map_add' := by intros; simp
      map_smul' := by intros; simp
      map_one_eq_zero' := by simp
      leibniz' := by intro x y; simp [snd_mul,h₀,mul_comm] }
  refine ⟨D,fun k => ?_⟩
  change (l (g (X (some k)))).snd = _
  rw [hl]
  change (aeval u (X (some k) : MvPolynomial (Option n) K)).snd = _
  rw [aeval_X]
  simp [u]

end TensorRigidity.Sharp
