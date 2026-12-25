import TwistCompatibility.Genus2.Minors.Coordinates

noncomputable section
namespace TwistCompatibility.Genus2.Minors
open Matrix Module Submodule LinearMap
variable {ι κ τ K L : Type} [Field K] [Field L] [Fintype τ] [Fintype ι]

/-- Reduced subspace over a field of definition or over any extension.
R specifies the basis of the horizontal projection. A is the induced form. -/
def presented (R : Matrix τ ι K) (A : Matrix ι ι K) :
    Submodule K ((τ → K) × (τ → K)) where
  carrier := {p | ∃ x, R *ᵥ x = p.1 ∧ A *ᵥ x + Rᵀ *ᵥ p.2 = 0}
  zero_mem' := ⟨0,by simp,by simp⟩
  add_mem' := by
    rintro p q ⟨x,hx,h₁⟩ ⟨y,hy,h₂⟩
    exact ⟨x+y,by simp [mulVec_add,hx,hy],by
      rw [Prod.snd_add,mulVec_add,mulVec_add,add_add_add_comm,h₁,h₂,zero_add]⟩
  smul_mem' := by
    rintro a p ⟨x,hx,h⟩
    exact ⟨a • x,by simp [mulVec_smul,hx],by
      change A *ᵥ (a • x) + Rᵀ *ᵥ (a • p.2) = 0
      rw [mulVec_smul,mulVec_smul,← smul_add,h,smul_zero]⟩

theorem leftInverse {R : Matrix τ ι K} [DecidableEq ι] (hr : Function.Injective R.mulVec) :
    ∃ S : Matrix ι τ K, S * R = 1 := by
  classical
  obtain ⟨S,h⟩ := LinearMap.exists_leftInverse_of_injective R.mulVecLin (ker_eq_bot.mpr hr)
  refine ⟨LinearMap.toMatrix' S,?_⟩
  have h' : LinearMap.toMatrix' R.mulVecLin = R := by ext i j; simp
  rw [← h', ← LinearMap.toMatrix'_comp,h,LinearMap.toMatrix'_id]

theorem map_independent (f : K →+* L) {R : Matrix τ ι K} (hr : Function.Injective R.mulVec) :
    Function.Injective (R.map f).mulVec := by
  classical
  obtain ⟨S,h⟩ := leftInverse hr
  intro x y e
  have g := congrArg (S.map f).mulVec e
  rwa [mulVec_mulVec,mulVec_mulVec,← Matrix.map_mul,h,Matrix.map_one _ (map_zero f) (map_one f),
    one_mulVec,one_mulVec] at g

variable [CharP K 2]

theorem present_eq {W : Submodule K ((τ → K) × (τ → K))} {R Q : Matrix τ ι K}
    (hw : SelfDual W) (h : Lifts W R Q) : presented R (Rᵀ * Q) = W := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨u,hx,hy⟩
    change R *ᵥ u = x at hx
    subst x
    exact (hw.member_iff h u y).mpr hy
  · intro hxy
    obtain ⟨u,rfl⟩ := h.projects hxy
    exact ⟨u,rfl,(hw.member_iff h u y).mp hxy⟩

theorem dualEquation {R : Matrix τ ι K} {A : Matrix ι ι K} (ha : Aᵀ = A)
    (x v : ι → K) (y : τ → K) (hy : A *ᵥ x + Rᵀ *ᵥ y = 0) :
    (R *ᵥ v) ⬝ᵥ y = x ⬝ᵥ (A *ᵥ v) := by
  rw [dotProduct_comm,← dotProduct_transpose_mulVec,
    (eq_neg_of_add_eq_zero_right hy).trans (by ext; exact CharTwo.neg_eq _)]
  exact Matrix.IsSymm.dotProduct_mulVec_comm ha

theorem selfDual_presented {R : Matrix τ ι K} (hr : Function.Injective R.mulVec)
    {A : Matrix ι ι K} (ha : Aᵀ = A) : SelfDual (presented R A) := by
  classical
  obtain ⟨S,hs⟩ := leftInverse hr
  have hs' : Rᵀ * Sᵀ = 1 := by rw [← transpose_mul,hs,transpose_one]
  intro x y
  constructor
  · rintro ⟨u,hu,hy⟩ t z ⟨v,hv,hz⟩
    change R *ᵥ u = x at hu
    change R *ᵥ v = t at hv
    subst x t
    rw [dotProduct_comm z,dualEquation ha u v y hy,dualEquation ha v u z hz,
      Matrix.IsSymm.dotProduct_mulVec_comm ha,CharTwo.add_self_eq_zero]
  intro h
  have h₁ : R *ᵥ (S *ᵥ x) = x := by
    ext i
    let e : τ → K := Pi.single i (1 : K)
    have hv : (0,e + Sᵀ *ᵥ (Rᵀ *ᵥ e)) ∈ presented R A := by
      refine ⟨0,mulVec_zero _,?_⟩
      change A *ᵥ 0 + Rᵀ *ᵥ (e + Sᵀ *ᵥ (Rᵀ *ᵥ e)) = 0
      rw [mulVec_zero,zero_add,mulVec_add,mulVec_mulVec,hs',one_mulVec]
      ext; exact CharTwo.add_self_eq_zero _
    have hh := h _ _ hv
    rw [zero_dotProduct,zero_add,add_dotProduct,
      dotProduct_comm (Sᵀ *ᵥ _), dotProduct_transpose_mulVec,
      dotProduct_comm (Rᵀ *ᵥ e),dotProduct_transpose_mulVec] at hh
    simp only [e,single_dotProduct,one_mul] at hh
    exact (eq_neg_of_add_eq_zero_right hh).trans (CharTwo.neg_eq _)
  refine ⟨S *ᵥ x,h₁,?_⟩
  ext i
  let e : ι → K := Pi.single i (1 : K)
  have hv : (R *ᵥ e,Sᵀ *ᵥ (A *ᵥ e)) ∈ presented R A := by
    refine ⟨e,rfl,?_⟩
    change A *ᵥ e + Rᵀ *ᵥ (Sᵀ *ᵥ (A *ᵥ e)) = 0
    rw [mulVec_mulVec,hs',one_mulVec]
    ext; exact CharTwo.add_self_eq_zero _
  have hh := h _ _ hv
  rw [dotProduct_comm (R *ᵥ e),← dotProduct_transpose_mulVec,
    dotProduct_comm (Sᵀ *ᵥ _),dotProduct_transpose_mulVec S,
    dotProduct_comm (A *ᵥ e),Matrix.IsSymm.dotProduct_mulVec_comm ha,add_comm] at hh
  simp only [e,single_dotProduct,one_mul] at hh
  exact hh

end TwistCompatibility.Genus2.Minors
