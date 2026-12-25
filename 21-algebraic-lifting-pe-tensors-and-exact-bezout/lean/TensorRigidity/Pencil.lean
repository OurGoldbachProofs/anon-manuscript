import TensorRigidity.PencilRank
import TensorRigidity.PencilSlots

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TensorRigidity.Pencil
open Matrix LinearMap Module

variable {K L m J I : Type*} [Field K] [Field L] [DecidableEq J]

theorem move_map (A B : Matrix m (J → m) K) (h : Movable A B)
    (g : K →+* L) : Movable (A.map g) (B.map g) := by
  intro j t a
  obtain ⟨u, hu⟩ := h j t a
  exact ⟨u, fun k => ⟨congrArg g (hu k).1, congrArg g (hu k).2⟩⟩

variable [Fintype m] [Fintype J]
open MvPolynomial

/-- Cancellation as a polynomial, including over small base fields. -/
def FormalZero (B : Matrix m (J → m) K) : Prop :=
  ∑ w : Option J → m, (∏ i, X (w i)) * C (B (w none) (w ∘ some)) = 0

theorem eval_diagonal (B : Matrix m (J → m) K) (h : FormalZero B)
    (g : K →+* L) : VanishingDiagonal (B.map g) := by
  intro x
  have h' := congrArg (eval₂Hom g x) (show ∑ w : Option J → m,
    (∏ i, X (w i)) * C (B (w none) (w ∘ some)) = 0 from h)
  simp only [map_sum, map_mul, map_prod, eval₂Hom_X', eval₂Hom_C, map_zero] at h'
  rw [← h']
  simp only [vecMul_apply, dotProduct, col_apply, map_apply, Finset.sum_mul]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (Equiv.piOptionEquivProd (β := fun _ : Option J => m)).symm
  rintro ⟨a,t⟩
  rw [Fintype.prod_option]
  change x a * g (B a t) * ∏ j, x (t j) = (x a * ∏ j, x (t j)) * g (B a t)
  ring

/-- The maximum over the listed specializations equals the rank over the
one-variable rational function field. The list need not be the entire
coefficient field, so the result also handles partial specializations. -/
theorem max_rank [Fintype I] [Nonempty I]
    (A B : Matrix m (J → m) K) (hm : Movable A B) (hd : FormalZero B)
    (c : I → K) (hc : Function.Injective c)
    (h : B.rank ≤ Fintype.card I) :
    IsGreatest (Set.range fun i => (A + c i • B).rank)
      (A.map RatFunc.C + (RatFunc.X : RatFunc K) • B.map RatFunc.C).rank := by
  have hB : (B.map RatFunc.C).rank ≤ Fintype.card I := by
    rw [extend_rank]
    exact h
  obtain ⟨i, hi⟩ := attain_rank _ _ (move_map A B hm RatFunc.C)
    (eval_diagonal B hd RatFunc.C) (RatFunc.C ∘ c) (RatFunc.C_injective.comp hc)
    hB RatFunc.X
  have hu : A.map RatFunc.C + (RatFunc.C ∘ c) i • B.map RatFunc.C =
      (A + c i • B).map RatFunc.C := by
    ext
    simp
  rw [hu, extend_rank] at hi
  refine ⟨⟨i, le_antisymm (specialization A B (c i)) hi⟩, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact specialization A B (c j)

theorem finite_field_max [Fintype K]
    (A B : Matrix m (J → m) K) (hm : Movable A B) (hd : FormalZero B)
    (h : B.rank ≤ Fintype.card K) :
    IsGreatest (Set.range fun c : K => (A + c • B).rank)
      (A.map RatFunc.C + (RatFunc.X : RatFunc K) • B.map RatFunc.C).rank :=
  max_rank A B hm hd _root_.id Function.injective_id h

end TensorRigidity.Pencil
