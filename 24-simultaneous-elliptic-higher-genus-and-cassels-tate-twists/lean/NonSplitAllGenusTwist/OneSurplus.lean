import NonSplitAllGenusTwist.BlockDeterminant

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NonSplitAllGenusTwist.Block
open Matrix Finset Module
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def repair (u : ι → F) (j : ι) : Matrix ι ι F :=
  vecMulVec u (Pi.single j 1)

theorem action (A : Matrix ι ι F) (u x : ι → F) (j : ι) :
    (A + repair u j) *ᵥ x = A *ᵥ x + x j • u := by
  rw [add_mulVec, repair, vecMulVec_mulVec, single_dotProduct, one_mul]
  ext i
  simp [mul_comm]

theorem repair_bound (A : Matrix ι ι F) (j : ι) (u : ι → F)
    (h : (A + repair u j).det ≠ 0) : nullity A ≤ 1 := by
  let f : LinearMap.ker A.mulVecLin →ₗ[F] F :=
    (LinearMap.proj j).comp (LinearMap.ker A.mulVecLin).subtype
  have hi : Function.Injective f := by
    intro x y he
    change x.val j = y.val j at he
    apply Subtype.ext
    apply Matrix.mulVec_injective_of_det_ne_zero h
    have hx : A *ᵥ x.val = 0 := x.property
    have hy : A *ᵥ y.val = 0 := y.property
    rw [action, action, hx, hy, he]
  simpa [nullity] using LinearMap.finrank_le_finrank_of_injective hi

theorem repair_iff (A : Matrix ι ι F) : nullity A = 1 ↔
    A.det = 0 ∧ ∃ j u, (A + repair u j).det ≠ 0 := by
  have hs : A.det = 0 ↔ nullity A ≠ 0 := by simp [nullity_zero]
  constructor
  · intro h
    have hd := hs.mpr (by omega)
    refine ⟨hd, ?_⟩
    obtain ⟨x,hx,hk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
    change x j ≠ 0 at hj
    have hn : ¬ Function.Surjective A.mulVec := by
      rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, hd]
      simp
    unfold Function.Surjective at hn
    push Not at hn
    obtain ⟨u,hu⟩ := hn
    refine ⟨j,u,fun he => ?_⟩
    obtain ⟨y,hy,hy'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
    rw [action] at hy'
    have hbit : ∀ t : F, t = 0 ∨ t = 1 := by decide
    rcases hbit (y j) with heq | heq
    · rw [heq, zero_smul, add_zero] at hy'
      let v : LinearMap.ker A.mulVecLin := ⟨x,hk⟩
      let w : LinearMap.ker A.mulVecLin := ⟨y,hy'⟩
      have hv : v ≠ 0 := fun hz => hx (congrArg Subtype.val hz)
      obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one h hv w
      have he' : c • x = y := congrArg Subtype.val hc
      rcases hbit c with rfl | rfl
      · rw [zero_smul] at he'
        exact hy he'.symm
      rw [one_smul] at he'
      exact hj (by rw [he', heq])
    rw [heq, one_smul] at hy'
    apply hu y
    ext i
    exact CharTwo.add_eq_zero.mp (congrFun hy' i)
  · rintro ⟨hz,j,u,hu⟩
    have hl := repair_bound A j u hu
    have hn := hs.mp hz
    omega

variable {P : Type} [DecidableEq P]

def oneBit (A : Matrix ι ι F) (j : ι) (u : ι → F) : F :=
  (1 + A.det) * (A + repair u j).det

theorem one_test (A : Matrix ι ι F) :
    nullity A = 1 ↔ ∃ j u, oneBit A j u ≠ 0 := by
  have h : ∀ a b : F, (1+a)*b ≠ 0 ↔ a = 0 ∧ b ≠ 0 := by decide
  simp only [repair_iff, oneBit, h]
  grind

def oneCoeff (p : ι → P) (A D : Matrix ι ι F) (j : ι) (u : ι → F)
    (T : Finset P) : F := ∑ S ∈ T.powerset, oneBit (atLabel p A D S) j u

theorem admissible_one (p : ι → P) (A D : Matrix ι ι F) :
    (∃ j u T, oneCoeff p A D j u T ≠ 0) ↔ ∃ T, nullity (atLabel p A D T) = 1 := by
  have h (j : ι) (u : ι → F) :
      (∃ T, oneCoeff p A D j u T ≠ 0) ↔ ∃ T, oneBit (atLabel p A D T) j u ≠ 0 :=
    detect (fun T => oneBit (atLabel p A D T) j u)
  simp_rw [h, one_test]
  grind

end NonSplitAllGenusTwist.Block
