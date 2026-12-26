import Char2Symplectic.HermExchange

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Hermitian
open scoped symmDiff
variable {ι K : Type*}

def twisted (P : Set ι → Prop) (A : Set ι) (X : Set ι) := P (X ∆ A)

/-- Independent twists require only an equality or a disequality
at each matched coordinate. -/
theorem pairedIntersection (P Q : Set ι → Prop) (A B : Set ι) :
    (∃ X, twisted P A X ∧ twisted Q B X) ↔
    ∃ Y Z, P Y ∧ Q Z ∧ ∀ i, (i ∈ A ∆ B ↔ (i ∈ Y ↔ i ∉ Z)) := by
  constructor
  · rintro ⟨X,hX,hY⟩
    refine ⟨X ∆ A, X ∆ B,hX,hY,fun i => ?_⟩
    simp only [Set.mem_symmDiff]
    tauto
  rintro ⟨Y,Z,hY,hZ,h⟩
  refine ⟨Y ∆ A, ?_, ?_⟩
  · rw [twisted, symmDiff_symmDiff_cancel_right]
    exact hY
  have he : Y ∆ A ∆ B = Z := by
    ext i
    have h' := h i
    simp only [Set.mem_symmDiff] at h' ⊢
    tauto
  rw [twisted,he]
  exact hZ

variable [Fintype ι] [DecidableEq ι] [Field K]

theorem witnessPivot {H : Matrix ι ι K} (X : Set ι) (hx : Feasible H X)
    (P : Set ι → Prop) :
    (∃ Y, Feasible H Y ∧ P Y) ↔
    ∃ D, Feasible (pivot H X) D ∧ P (X ∆ D) := by
  constructor
  · rintro ⟨Y,hy,hp⟩
    refine ⟨X ∆ Y,?_,?_⟩
    · rw [pivot_twist hx, symmDiff_symmDiff_cancel_left]
      exact hy
    rw [symmDiff_symmDiff_cancel_left]
    exact hp
  rintro ⟨D,hd,hp⟩
  exact ⟨_,(pivot_twist hx _).mp hd,hp⟩

omit [Fintype ι] [DecidableEq ι] in
/-- A step that imposes a previously violated pair. Existing
satisfied pairs are imposed on the set of changes unchanged. -/
theorem brokenPair (X D : Set ι) (p q : ι) :
    (p ∈ X ∆ D ↔ q ∈ X ∆ D) ↔ ((p ∈ X ↔ q ∈ X) ↔ (p ∈ D ↔ q ∈ D)) := by
  simp only [Set.mem_symmDiff]
  tauto

theorem forceOne (z : K) (h : z ≠ 0) :
    (!![0,z;1,0] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 ∧
    (!![0,z,1;z,0,1;1,1,0] : Matrix (Fin 3) (Fin 3) K).det = z+z := by
  simp [Matrix.det_fin_two,Matrix.det_fin_three,h]

end Char2Symplectic.Hermitian
