import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TensorRigidity.Pencil
open Matrix LinearMap Module

variable {K I U V : Type*} [Field K]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup V] [Module K V]

/-- The residues at distinct pencil poles are independent.  Instead of clearing
denominators, project the resolvent onto a section of its range and read its
simple eigenvalues. The argument works even if the rectangular pencil has a
permanent kernel. -/
theorem pole_independence (A B : U →ₗ[K] V) (z : K)
    (c : I → K) (hc : Function.Injective c)
    (h : ∀ i, finrank K (range (A + c i • B)) < finrank K (range (A + z • B))) :
    ∃ w : I → U, (∀ i, (A + c i • B) (w i) = 0) ∧
      LinearIndependent K (fun i => B.rangeRestrict (w i)) := by
  let M := A + z • B
  obtain ⟨g, hg⟩ := M.rangeRestrict.exists_rightInverse_of_surjective
    (range_rangeRestrict M)
  obtain ⟨P, hP⟩ := M.range.subtype.exists_leftInverse_of_injective
    M.range.ker_subtype
  have hzero (i : I) : ∃ y : range M, y ≠ 0 ∧ (A + c i • B) (g y) = 0 := by
    let f := (A + c i • B).rangeRestrict.comp g
    obtain ⟨y, hy, hy'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (ker_ne_bot_of_finrank_lt (f := f) (h i))
    exact ⟨y, hy', congrArg Subtype.val (mem_ker.mp hy)⟩
  choose y hy he using hzero
  refine ⟨fun i => g (y i), he, ?_⟩
  let L := B.rangeRestrict.comp (g.comp (P.comp B.range.subtype))
  apply Module.End.eigenvectors_linearIndependent' L (fun i => (z - c i)⁻¹)
  · intro i j h'
    exact hc (sub_right_inj.mp (inv_injective h'))
  intro i
  have eq : (y i : V) = (z - c i) • B (g (y i)) := by
    have h1 : M (g (y i)) = (y i : V) :=
      congrArg Subtype.val (LinearMap.congr_fun hg (y i))
    rw [← h1]
    change A (g (y i)) + z • B (g (y i)) = _
    have h2 : A (g (y i)) + c i • B (g (y i)) = 0 := he i
    rw [sub_smul, ← sub_eq_zero]
    rw [show ∀ a b d : V, a + b - (b - d) = a + d by intros; abel, h2]
  have ynz : (y i : V) ≠ 0 := fun H => hy i (Subtype.ext H)
  have hn : z - c i ≠ 0 := by
    intro H
    exact ynz (by rw [eq, H, zero_smul])
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · have h3 : P (B (g (y i))) = (z - c i)⁻¹ • y i := by
      rw [← (inv_smul_eq_iff₀ hn).mpr eq, map_smul]
      congr 1
      exact LinearMap.congr_fun hP (y i)
    change B.rangeRestrict (g (P (B (g (y i))))) = _
    rw [h3, map_smul, map_smul]
  · intro H
    have h4 : B (g (y i)) = 0 := congrArg Subtype.val H
    exact ynz (by rw [eq, h4, smul_zero])

variable {m n : Type*} [Fintype m]

theorem row_rank [Fintype n] (M : Matrix m n K) :
    finrank K M.vecMulLinear.range = M.rank := by
  rw [← M.mulVecLin_transpose, ← M.rank_transpose]
  rfl

theorem row_line (A B : Matrix m n K) (z : K) :
    (A + z • B).vecMulLinear = A.vecMulLinear + z • B.vecMulLinear := by
  ext x t
  simp only [vecMulLinear_apply, vecMul_add, vecMul_smul, LinearMap.add_apply,
    LinearMap.smul_apply]

theorem pole_basis [Fintype n] [Fintype I] (A B : Matrix m n K) (z : K)
    (c : I → K) (hc : Function.Injective c)
    (h : ∀ i, (A + c i • B).rank < (A + z • B).rank)
    (hb : B.rank ≤ Fintype.card I) :
    ∃ w : I → m → K, (∀ i, w i ᵥ* (A + c i • B) = 0) ∧
      ∃ b : Basis I K B.vecMulLinear.range, ∀ i, (b i : n → K) = w i ᵥ* B := by
  obtain ⟨w, hw, hi⟩ := pole_independence A.vecMulLinear B.vecMulLinear z c hc
    (by intro i; rw [← row_line, ← row_line, row_rank, row_rank]; exact h i)
  have ht := hi.span_eq_top_of_card_eq_finrank'
    (le_antisymm hi.fintype_card_le_finrank ((row_rank B).le.trans hb))
  refine ⟨w, ?_, Basis.mk hi ht.ge, ?_⟩
  · intro i
    rw [← vecMulLinear_apply, row_line]
    exact hw i
  · intro i
    rw [Basis.mk_apply]
    rfl

end TensorRigidity.Pencil
