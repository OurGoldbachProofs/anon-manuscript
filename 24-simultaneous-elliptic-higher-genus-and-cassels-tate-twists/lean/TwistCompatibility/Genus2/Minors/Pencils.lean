import TwistCompatibility.Genus2.Minors.Shear

noncomputable section
namespace TwistCompatibility.Genus2.Minors
open Matrix Module Submodule LinearMap
variable {ι κ τ K L : Type} [Field K] [Field L] [Fintype τ] [Fintype ι]
variable [Fintype κ] [DecidableEq κ] {r : κ → ℕ}

def pick (K : Type) [Field K] (r : κ → ℕ) (i : κ) : Matrix (Fin (r i)) (Sites r) K :=
  Matrix.of fun j x => if Sigma.mk i j = x then 1 else 0

def slope (r : κ → ℕ) (t : κ → K) := ∑ i, t i • pull (pick K r i)

omit [Fintype ι] in
theorem restrict_mul (R : Matrix (Sites r) ι K) (i : κ) :
    pick K r i * R = components R i := by
  ext u v
  simp [pick,Matrix.mul_apply,ite_mul,components]

omit [Fintype ι] in
theorem restrict_slope (R : Matrix (Sites r) ι K) (t : κ → K) :
    Rᵀ * slope r t * R = ∑ i, t i • pull (components R i) := by
  rw [slope, Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← restrict_mul, pull, pull,transpose_mul, Matrix.mul_smul,Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

theorem slope_symm (r : κ → ℕ) (t : κ → K) : (slope r t)ᵀ = slope r t := by
  simp [slope,transpose_sum,pull_symm]

theorem slope_at (t : κ → K) (x : Sites r → K) (i : κ) :
    (slope r t *ᵥ x) ∘ (fun a : Fin (r i) => ⟨i,a⟩) = t i • (form K (r i) *ᵥ (x ∘ (fun a : Fin (r i) => ⟨i,a⟩))) := by
  ext a
  rw [slope,Matrix.sum_mulVec,Function.comp_apply,Finset.sum_apply,Finset.sum_eq_single i]
  · have he : pick K r i *ᵥ x = x ∘ (fun a : Fin (r i) => ⟨i,a⟩) := by
      ext j; simp [pick,mulVec,dotProduct,ite_mul]
    rw [smul_mulVec,pull,← mulVec_mulVec,← mulVec_mulVec,he]
    let y := form K (r i) *ᵥ (x ∘ (fun a : Fin (r i) => ⟨i,a⟩))
    change t i * ((pick K r i)ᵀ).mulVec y ⟨i,a⟩ = t i * y a
    simp [pick, mulVec,dotProduct,ite_mul]
  · intro j _ hj
    rw [smul_mulVec,pull,← mulVec_mulVec,← mulVec_mulVec]
    simp [pick,mulVec,dotProduct,hj,Matrix.mul_apply,Function.swap]
  · simp

theorem extract_at (I : Finset κ) (x : Sites r → K) (u : Rows r I) :
    (extract K r I *ᵥ x) u = x u.val := by
  simp [extract,mulVec,dotProduct,ite_mul]

theorem embed_at (I : Finset κ) (z : Rows r I → K) (u : Rows r I) :
    ((extract K r I)ᵀ *ᵥ z) u.val = z u := by
  simp [extract,mulVec,dotProduct,ite_mul,← Subtype.ext_iff]

theorem embed_off (I : Finset κ) (z : Rows r I → K) (i : κ) (hi : i ∉ I) (a : Fin (r i)) :
    ((extract K r I)ᵀ *ᵥ z) ⟨i,a⟩ = 0 := by
  have he (u : Rows r I) : u.val ≠ ⟨i,a⟩ := by
    intro h
    have hu := u.property
    rw [h] at hu
    exact hi hu
  simp [extract,mulVec,dotProduct,he]

variable [CharP K 2]

def pencil (r : κ → ℕ) (z : Finset κ × (κ → K)) :=
  graph (slope r z.2) (extract K r z.1)

/-- A block in I is vertical. Every other block has its own slope
with respect to the rank-one identity or the rank-two exchange. -/
theorem pencil_iff (I : Finset κ) (t : κ → K) (x y : Sites r → K) :
    (x,y) ∈ pencil r (I,t) ↔
      (∀ i ∈ I, x ∘ (fun a : Fin (r i) => ⟨i,a⟩) = 0) ∧
      (∀ i ∉ I, y ∘ (fun a : Fin (r i) => ⟨i,a⟩) = t i • (form K (r i) *ᵥ (x ∘ (fun a : Fin (r i) => ⟨i,a⟩)))) := by
  rw [pencil,graph_iff]
  constructor
  · rintro ⟨hx,z,rfl⟩
    constructor
    · intro i hi
      ext a
      exact (extract_at I x ⟨⟨i,a⟩,hi⟩).symm.trans (congrFun hx _)
    intro i hi
    rw [← slope_at]
    ext a
    simp only [Function.comp_apply,Pi.add_apply,embed_off I z i hi,add_zero]
  · rintro ⟨hx,hy⟩
    constructor
    · ext u
      exact (extract_at I x u).trans (congrFun (hx u.val.1 u.property) u.val.2)
    let z : Rows r I → K := fun u => y u.val + (slope r t *ᵥ x) u.val
    refine ⟨z,?_⟩
    ext ⟨i,a⟩
    dsimp only [Pi.add_apply]
    by_cases h : i ∈ I
    · have hu := embed_at I z ⟨⟨i,a⟩,h⟩
      dsimp only [z] at hu
      rw [hu,add_comm _ (y _ + _),add_assoc,CharTwo.add_self_eq_zero,add_zero]
    · rw [embed_off I z i h,add_zero]
      exact congrFun ((hy i h).trans (slope_at t x i).symm) a

theorem pencil_coordinates {R : Matrix (Sites r) ι K} (hr : Function.Injective R.mulVec)
    (A : Matrix ι ι K) (ha : Aᵀ = A) (z : Finset κ × (κ → K)) :
    finrank K (presented R A ⊓ pencil r z : Submodule K _) =
      nullity (projective A (components R) z) := by
  rw [pencil,graph_coordinates hr A ha _ (slope_symm _ _) _ (extract_injective _),
    restrict_slope,extract_mul]
  rfl

end TwistCompatibility.Genus2.Minors
