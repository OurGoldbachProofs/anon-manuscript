import AllGenusPrimeTwist.FamilyCertificate
import AllGenusPrimeTwist.BlockDeterminant

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! At a separated auxiliary prime the old generators are local squares.
In suitable rows its equations are just the identity on the new valuations. -/
namespace AllGenusPrimeTwist.Family
open Matrix Module LinearMap
variable {ι τ : Type} [Fintype ι] [Fintype τ] [DecidableEq τ]

def enlarged (A : Matrix ι ι F) (B : Matrix ι τ F) :=
  Matrix.fromBlocks A B (0 : Matrix τ ι F) (1 : Matrix τ τ F)

theorem split_test (A : Matrix ι ι F) (B : Matrix ι τ F)
    (x : ι → F) (y : τ → F) :
    enlarged A B *ᵥ Sum.elim x y = 0 ↔ A *ᵥ x = 0 ∧ y = 0 := by
  rw [enlarged, fromBlocks_mulVec]
  simp only [zero_mulVec,one_mulVec,zero_add]
  constructor
  · intro h
    have hy : y = 0 := funext fun i => congrFun h (Sum.inr i)
    refine ⟨?_,hy⟩
    subst y
    simpa using (show A *ᵥ x + B *ᵥ 0 = 0 from funext fun i => congrFun h (Sum.inl i))
  rintro ⟨hx,rfl⟩
  ext i
  cases i <;> simp [hx]

def inclusion (A : Matrix ι ι F) (B : Matrix ι τ F) :
    ker A.mulVecLin →ₗ[F] ker (enlarged A B).mulVecLin where
  toFun x := ⟨Sum.elim x.val 0,(split_test A B _ _).mpr ⟨x.property,rfl⟩⟩
  map_add' := by
    intro x y
    apply Subtype.ext
    ext i
    cases i <;> simp
  map_smul' := by
    intro c x
    apply Subtype.ext
    ext i
    cases i <;> simp

theorem stable (A : Matrix ι ι F) (B : Matrix ι τ F) :
    Block.nullity (enlarged A B) = Block.nullity A := by
  have hi : Function.Injective (inclusion A B) := by
    intro x y h
    apply Subtype.ext
    exact funext fun i => congrFun (congrArg Subtype.val h) (Sum.inl i)
  have hs : Function.Surjective (inclusion A B) := by
    intro z
    let x := z.val ∘ Sum.inl
    let y := z.val ∘ Sum.inr
    have e : Sum.elim x y = z.val := by ext i; cases i <;> rfl
    obtain ⟨hx,hy⟩ := (split_test A B x y).mp (by rw [e]; exact z.property)
    refine ⟨⟨x,hx⟩,Subtype.ext ?_⟩
    change Sum.elim x 0 = z.val
    rwa [← hy]
  exact (LinearEquiv.ofBijective (inclusion A B) ⟨hi,hs⟩).finrank_eq.symm

end AllGenusPrimeTwist.Family
