import TwistCompatibility.Genus2.Minors.Projection

noncomputable section
namespace TwistCompatibility.Genus2.Minors
open Matrix Module Submodule LinearMap
variable {ι κ τ K : Type} [Field K] [Fintype τ] [Fintype ι]

variable {β : Type} [Fintype β]
variable {W : Submodule K ((τ → K) × (τ → K))} {R Q : Matrix τ ι K}

/-- E extracts the coordinates of all vertical blocks. The other blocks
are horizontal. -/
def axes (E : Matrix β τ K) :=
  (LinearMap.ker E.mulVecLin).prod (LinearMap.range Eᵀ.mulVecLin)

def reconstruct (R : Matrix τ ι K) (E : Matrix β τ K) :
    (ι ⊕ β → K) →ₗ[K] ((τ → K) × (τ → K)) :=
  (R.mulVecLin.comp (LinearMap.funLeft K K Sum.inl)).prod
    (Eᵀ.mulVecLin.comp (LinearMap.funLeft K K Sum.inr))

omit [Fintype τ] in
theorem reconstruct_injective (L : Lifts W R Q) (E : Matrix β τ K)
    (he : Function.Injective Eᵀ.mulVec) : Function.Injective (reconstruct R E) := by
  intro x y h
  have hl : x ∘ Sum.inl = y ∘ Sum.inl := L.independent (congrArg Prod.fst h)
  have hr : x ∘ Sum.inr = y ∘ Sum.inr := he (congrArg Prod.snd h)
  ext (i|i)
  · exact congrFun hl i
  · exact congrFun hr i

variable [CharP K 2]

theorem axis_kernel (hw : SelfDual W) (L : Lifts W R Q) (E : Matrix β τ K)
    (z : ι ⊕ β → K) :
    (fromBlocks (Rᵀ * Q) (E * R)ᵀ (E * R) 0) *ᵥ z = 0 ↔
    (reconstruct R E z ∈ W ∧ (E * R) *ᵥ (z ∘ Sum.inl) = 0) := by
  let x := z ∘ Sum.inl
  let y := z ∘ Sum.inr
  change _ ↔ (R *ᵥ x,Eᵀ *ᵥ y) ∈ W ∧ _
  rw [hw.member_iff L, mulVec_mulVec y, ← transpose_mul, fromBlocks_mulVec, zero_mulVec, add_zero]
  constructor
  · intro h
    exact ⟨funext fun j => congrFun h (Sum.inl j),funext fun j => congrFun h (Sum.inr j)⟩
  · rintro ⟨h,h'⟩
    ext (i|i)
    · exact congrFun h i
    · exact congrFun h' i

theorem coordinates (hw : SelfDual W) (L : Lifts W R Q) (E : Matrix β τ K)
    (he : Function.Injective Eᵀ.mulVec) :
    finrank K (W ⊓ axes E : Submodule K ((τ → K) × (τ → K))) =
      nullity (fromBlocks (Rᵀ * Q) (E * R)ᵀ (E * R) 0) := by
  let B := fromBlocks (Rᵀ * Q) (E * R)ᵀ (E * R) 0
  have hmap : (ker B.mulVecLin).map (reconstruct R E) = W ⊓ axes E := by
    apply le_antisymm
    · rintro _ ⟨z,hz,rfl⟩
      obtain ⟨h,h'⟩ := (axis_kernel hw L E z).mp hz
      rw [← mulVec_mulVec] at h'
      exact ⟨h,h',z ∘ Sum.inr,rfl⟩
    · rintro ⟨x,y⟩ ⟨hxy,hx,hy⟩
      obtain ⟨u,hu⟩ := L.projects hxy
      obtain ⟨v,hv⟩ := hy
      let z := Sum.elim u v
      have hz : reconstruct R E z = (x,y) := Prod.ext hu hv
      refine ⟨z, (axis_kernel hw L E z).mpr ⟨hz.symm ▸ hxy,?_⟩, hz⟩
      change (E * R) *ᵥ u = 0
      rw [← mulVec_mulVec,hu]
      exact hx
  have h := restrictedRank (reconstruct R E) (ker B.mulVecLin)
  rw [hmap, LinearMap.ker_eq_bot.mpr (reconstruct_injective L E he), inf_bot_eq,
    finrank_bot,add_zero] at h
  exact h

variable [Fintype κ] [DecidableEq κ] {r : κ → ℕ}
abbrev Sites (r : κ → ℕ) := Σ i, Fin (r i)

def extract (K : Type) [Field K] (r : κ → ℕ) (I : Finset κ) :
    Matrix (Rows r I) (Sites r) K :=
  Matrix.of fun i j => if i.val = j then 1 else 0

def components (R : Matrix (Sites r) ι K) (i : κ) :=
  R.submatrix (Sigma.mk i) _root_.id

omit [CharP K 2] in
theorem extract_injective (I : Finset κ) : Function.Injective (extract K r I)ᵀ.mulVec := by
  intro x y h
  ext i
  have hi := congrFun h i.val
  simpa [extract, mulVec, dotProduct, Function.swap, ite_mul, ← Subtype.ext_iff] using hi

omit [CharP K 2] [Fintype ι] in
theorem extract_mul (R : Matrix (Sites r) ι K) (I : Finset κ) :
    extract K r I * R = stack (components R) I := by
  ext i j
  simp [extract,Matrix.mul_apply,ite_mul,stack,components]

/-- The minimum theorem in symplectic coordinates for every reduced
Lagrangian, with the prescribed constant kernel dimension restored. -/
theorem reduced_minimum (c : ℕ) (hr : ∀ i, r i = 1 ∨ r i = 2)
    (W : Submodule K ((Sites r → K) × (Sites r → K))) (hw : SelfDual W) :
    ∃ R Q : Matrix (Sites r) (Fin (finrank K (domain W))) K, Lifts W R Q ∧
      IsLeast (Set.range fun I =>
        c + finrank K (W ⊓ axes (extract K r I) : Submodule K _))
        (c + finrank K (domain W) - (universal (Rᵀ * Q) (components R)).rank) := by
  obtain ⟨R,Q,L⟩ := chooseLifts W
  refine ⟨R,Q,L,?_⟩
  have h := branch_minimum c hr _ (hw.symmetry L) (components R)
  rw [Fintype.card_fin] at h
  simp_rw [coordinates hw L _ (extract_injective _), extract_mul]
  exact h

end TwistCompatibility.Genus2.Minors
