import TwistCompatibility.Genus2.Minors.Reachability
import TwistCompatibility.Genus2.Reduction

noncomputable section
namespace TwistCompatibility.Genus2.Minors
open Matrix Module Submodule LinearMap
variable {ι κ τ K : Type} [Field K] [Fintype τ] [Fintype ι]

/-- A reduced Lagrangian in the dual bases of the two complementary endpoints. -/
def SelfDual (W : Submodule K ((τ → K) × (τ → K))) :=
  ∀ x y, (x,y) ∈ W ↔ ∀ u v, (u,v) ∈ W → u ⬝ᵥ y + v ⬝ᵥ x = 0

def domain (W : Submodule K ((τ → K) × (τ → K))) := W.map (LinearMap.fst K _ _)

/-- The columns of R are a basis of the horizontal projection. The columns
of Q complete them to arbitrary lifts in the reduced space. -/
structure Lifts (W : Submodule K ((τ → K) × (τ → K))) (R Q : Matrix τ ι K) : Prop where
  independent : Function.Injective R.mulVec
  spanning : LinearMap.range R.mulVecLin = domain W
  lift : ∀ i, (R.col i, Q.col i) ∈ W

theorem chooseLifts (W : Submodule K ((τ → K) × (τ → K))) :
    ∃ R Q : Matrix τ (Fin (finrank K (domain W))) K, Lifts W R Q := by
  let b := Module.finBasis K (domain W)
  let R := Matrix.of fun j i => (b i).val j
  have hr : R.col = (domain W).subtype ∘ b := rfl
  have hl (i) : ∃ v, (R.col i,v) ∈ W := by
    obtain ⟨⟨x,y⟩,h,hx⟩ := (b i).property
    change x = R.col i at hx
    subst x
    exact ⟨y,h⟩
  choose v hv using hl
  refine ⟨R,Matrix.of fun j i => v i j,?_,?_,hv⟩
  · rw [mulVec_injective_iff,hr]
    exact b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr (domain W).subtype_injective)
  · rw [range_mulVecLin,hr,Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top,
      Submodule.range_subtype]

variable {W : Submodule K ((τ → K) × (τ → K))} {R Q : Matrix τ ι K}

omit [Fintype τ] in
theorem Lifts.element (L : Lifts W R Q) (x : ι → K) : (R *ᵥ x,Q *ᵥ x) ∈ W := by
  have he : (R *ᵥ x,Q *ᵥ x) = ∑ i, x i • (R.col i,Q.col i) := by
    ext j <;> simp [mulVec,dotProduct,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,mul_comm]
  rw [he]
  exact Submodule.sum_mem W fun i _ => W.smul_mem _ (L.lift i)

omit [Fintype τ] in
theorem Lifts.projects (L : Lifts W R Q) {x y : τ → K} (h : (x,y) ∈ W) :
    ∃ z, R *ᵥ z = x := by
  have hx : x ∈ domain W := ⟨(x,y),h,rfl⟩
  rw [← L.spanning] at hx
  exact hx

theorem SelfDual.vertical_iff (hw : SelfDual W) (L : Lifts W R Q) (y : τ → K) :
    (0,y) ∈ W ↔ Rᵀ *ᵥ y = 0 := by
  rw [hw]
  constructor
  · intro h
    ext j
    have he := h _ _ (L.lift j)
    rw [dotProduct_zero,add_zero] at he
    exact he
  · intro h u v hu
    obtain ⟨x,rfl⟩ := L.projects hu
    rw [dotProduct_zero, add_zero, dotProduct_comm, ← dotProduct_transpose_mulVec, h,
      dotProduct_zero]

variable [CharP K 2]

theorem SelfDual.member_iff (hw : SelfDual W) (L : Lifts W R Q) (x : ι → K) (y : τ → K) :
    (R *ᵥ x, y) ∈ W ↔ (Rᵀ * Q) *ᵥ x + Rᵀ *ᵥ y = 0 := by
  rw [← mulVec_mulVec, ← mulVec_add, ← hw.vertical_iff L]
  have he : (R *ᵥ x, Q *ᵥ x) + (R *ᵥ x,y) = (0,Q *ᵥ x + y) :=
    Prod.ext (funext fun _ => CharTwo.add_self_eq_zero _) rfl
  rw [← he, Submodule.add_mem_iff_right W (L.element x)]

theorem SelfDual.symmetry (hw : SelfDual W) (L : Lifts W R Q) :
    (Rᵀ * Q)ᵀ = Rᵀ * Q := by
  ext i j
  have h := (hw _ _).mp (L.lift i) _ _ (L.lift j)
  have he := (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
  rw [dotProduct_comm (Q.col j)] at he
  exact he

omit [CharP K 2] in
theorem Lifts.alternating (L : Lifts W R Q) (hq : ∀ x y, (x,y) ∈ W → x ⬝ᵥ y = 0)
    (i : ι) : (Rᵀ * Q) i i = 0 := hq _ _ (L.lift i)

end TwistCompatibility.Genus2.Minors
