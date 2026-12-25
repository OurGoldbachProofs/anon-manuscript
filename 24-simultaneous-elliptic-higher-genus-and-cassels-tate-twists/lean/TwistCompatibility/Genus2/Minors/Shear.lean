import TwistCompatibility.Genus2.Minors.Presentation

noncomputable section
namespace TwistCompatibility.Genus2.Minors
open Matrix Module Submodule LinearMap
variable {ι κ τ K L : Type} [Field K] [Field L] [Fintype τ] [Fintype ι]
variable [CharP K 2]

theorem lifted_presented {R : Matrix τ ι K} (hr : Function.Injective R.mulVec)
    (A : Matrix ι ι K) : ∃ Q, Rᵀ * Q = A ∧ Lifts (presented R A) R Q := by
  classical
  obtain ⟨S,hs⟩ := leftInverse hr
  let Q := Sᵀ * A
  have he : Rᵀ * Q = A := by
    rw [show Q = _ from rfl, ← Matrix.mul_assoc, ← transpose_mul,hs,transpose_one,one_mul]
  have hu (x) : (R *ᵥ x, Q *ᵥ x) ∈ presented R A := by
    refine ⟨x,rfl,?_⟩
    change A *ᵥ x + Rᵀ *ᵥ (Q *ᵥ x) = 0
    rw [mulVec_mulVec,he]
    ext; exact CharTwo.add_self_eq_zero _
  refine ⟨Q,he,hr,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨_,hu u,rfl⟩
    · rintro ⟨⟨y,z⟩,⟨u,h,_⟩,rfl⟩
      exact ⟨u,h⟩
  intro i
  simpa only [mulVec_single_one] using hu (Pi.single i 1)

def shear (G : Matrix τ τ K) : ((τ → K) × (τ → K)) ≃ₗ[K] ((τ → K) × (τ → K)) where
  toFun p := (p.1, p.2 + G *ᵥ p.1)
  invFun p := (p.1, p.2 + G *ᵥ p.1)
  left_inv := by
    rintro ⟨x,y⟩
    simp only [Prod.mk.injEq,true_and,add_assoc]
    ext i; simp [CharTwo.add_self_eq_zero]
  right_inv := by
    rintro ⟨x,y⟩
    simp only [Prod.mk.injEq,true_and,add_assoc]
    ext i; simp [CharTwo.add_self_eq_zero]
  map_add' := by
    rintro ⟨x,y⟩ ⟨u,v⟩
    simp [mulVec_add,add_add_add_comm]
  map_smul' := by
    rintro a ⟨x,y⟩
    exact Prod.ext rfl (show a • y + G *ᵥ (a • x) = a • (y + G *ᵥ x) by
      rw [smul_add,mulVec_smul])

variable {β : Type} [Fintype β]

/-- All pairs with E x = 0 and y = G x modulo the vertical space. -/
def graph (G : Matrix τ τ K) (E : Matrix β τ K) :=
  (axes E).comap (shear G).toLinearMap

theorem graph_iff (G : Matrix τ τ K) (E : Matrix β τ K) (x y : τ → K) :
    (x,y) ∈ graph G E ↔ E *ᵥ x = 0 ∧ ∃ z, y = G *ᵥ x + Eᵀ *ᵥ z := by
  change E *ᵥ x = 0 ∧ (∃ z, Eᵀ *ᵥ z = y + G *ᵥ x) ↔ _
  apply and_congr_right
  intro _
  apply exists_congr
  intro z
  constructor
  · intro h
    rw [h,add_comm _ (y + _),add_assoc]
    ext; simp [CharTwo.add_self_eq_zero]
  · intro h
    rw [h,add_comm (G *ᵥ x),add_assoc]
    ext; simp [CharTwo.add_self_eq_zero]

theorem graph_map (G : Matrix τ τ K) (E : Matrix β τ K) :
    (graph G E).map (shear G).toLinearMap = axes E := by
  rw [graph,map_comap_eq,LinearMap.range_eq_top.mpr (shear G).surjective,top_inf_eq]

theorem rotate (G : Matrix τ τ K) (R : Matrix τ ι K) (A : Matrix ι ι K) :
    (presented R A).map (shear G).toLinearMap = presented R (A + Rᵀ * G * R) := by
  ext ⟨x,y⟩
  have h (u) (hu : R *ᵥ u = x) :
      (A + Rᵀ * G * R) *ᵥ u + Rᵀ *ᵥ y = A *ᵥ u + Rᵀ *ᵥ (y + G *ᵥ x) := by
    rw [add_mulVec, ← mulVec_mulVec,← mulVec_mulVec,hu,mulVec_add,add_right_comm,add_assoc]
  have he : (x,y) ∈ (presented R A).map (shear G).toLinearMap ↔
      (x,y + G *ᵥ x) ∈ presented R A := by
    change _ ↔ (shear G).symm (x,y) ∈ _
    constructor
    · rintro ⟨p,hp,e⟩
      rwa [← show shear G p = _ from e,LinearEquiv.symm_apply_apply]
    · intro hp
      exact ⟨_,hp,(shear G).apply_symm_apply _⟩
  rw [he]
  constructor
  · rintro ⟨u,hu,hv⟩
    exact ⟨u,hu,(h u hu).trans hv⟩
  · rintro ⟨u,hu,hv⟩
    exact ⟨u,hu,(h u hu).symm.trans hv⟩

theorem graph_coordinates {R : Matrix τ ι K} (hr : Function.Injective R.mulVec)
    (A : Matrix ι ι K) (ha : Aᵀ = A) (G : Matrix τ τ K) (hg : Gᵀ = G)
    (E : Matrix β τ K) (he : Function.Injective Eᵀ.mulVec) :
    finrank K (presented R A ⊓ graph G E : Submodule K _) =
      nullity (fromBlocks (A + Rᵀ * G * R) (E * R)ᵀ (E * R) 0) := by
  have hs : (A + Rᵀ * G * R)ᵀ = A + Rᵀ * G * R := by
    rw [transpose_add,ha,transpose_mul,transpose_mul,transpose_transpose,hg,Matrix.mul_assoc]
  obtain ⟨Q,hq,hl⟩ := lifted_presented hr (A + Rᵀ * G * R)
  have hm : ker (shear G).toLinearMap ≤ graph G E := by
    rw [ker_eq_bot.mpr (shear G).injective]; exact bot_le
  rw [← (shear G).finrank_map_eq, imageMeet hm,graph_map,rotate,
    coordinates (selfDual_presented hr hs) hl E he,hq]

end TwistCompatibility.Genus2.Minors
