import TwistCompatibility.Elliptic.Boundary.EqTangent
import TwistCompatibility.Elliptic.Boundary.EqCounting

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary.EqNine
open Matrix Module Finset
open scoped Classical
open TwistCompatibility.Upstream.Frequency

variable {K ι : Type} [Field K] [Fintype ι] {n m v g l r d : ℕ}

omit [Fintype ι] in
theorem rank_sum (C : Matrix ι (Fin n) K) :
    C.rank + finrank K (LinearMap.ker C.mulVecLin) = n := by
  simpa [rank,finrank_pi] using C.mulVecLin.finrank_range_add_finrank_ker

theorem joint_rank (Y : Matrix (Fin g) (Fin n) K) (D : Matrix (Fin m) (Fin n) K) :
    (fromRows Y D).rank = Y.rank + Tangent.restrictedRank Y D := by
  have hy := rank_sum Y
  have hd : Tangent.restrictedRank Y D ≤ finrank K (LinearMap.ker Y.mulVecLin) :=
    Submodule.finrank_map_le D.mulVecLin _
  have ht := rank_sum (fromRows Y D)
  rw [Tangent.kernel_dimension] at ht
  omega

variable [Fintype K] (C : Matrix ι (Fin n) K)
    (Z : Matrix (Fin n) (Fin v) K) (hi : Function.Injective Z.mulVec)
    (hz : LinearMap.range Z.mulVecLin = LinearMap.ker C.mulVecLin)

include hi hz in
theorem sum_kernel (f : Col K n → ℤ) :
    (∑ x, if C *ᵥ x = 0 then f x else 0) = ∑ z, f (Z *ᵥ z) := by
  rw [← sum_filter]
  symm
  apply sum_bij (fun z _ => Z *ᵥ z)
  · intro z _
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    apply (LinearMap.mem_ker (f := C.mulVecLin)).mp
    rw [← hz]
    exact ⟨z,rfl⟩
  · exact fun _ _ _ _ h => hi h
  · intro x hx
    have h : x ∈ LinearMap.range Z.mulVecLin := by
      rw [hz]
      exact LinearMap.mem_ker.mpr (mem_filter.mp hx).2
    obtain ⟨z,rfl⟩ := h
    exact ⟨z,mem_univ _,rfl⟩
  · intros; rfl

variable [CharP K 2]

include hi hz in
theorem restricted_sum (M : Matrix (Fin n) (Fin n) K) :
    gated M C 0 0 0 0 1 = bil (Zᵀ * M * Z) 0 0 := by
  have h (x : Col K n) :
      (∑ y, if C *ᵥ x = 0 ∧ C *ᵥ y = 0 then χ (y ⬝ᵥ M *ᵥ x) else 0) =
      if C *ᵥ x = 0 then ∑ w, χ (Z *ᵥ w ⬝ᵥ M *ᵥ x) else 0 := by
    by_cases ha : C *ᵥ x = 0
    · simp only [ha,true_and,↓reduceIte]
      exact sum_kernel C Z hi hz (fun y => χ (y ⬝ᵥ M *ᵥ x))
    · simp [ha]
  simp only [gated,bil,Pi.one_apply,one_mul,Pi.zero_apply,add_zero,h,
    ← mulVec_mulVec,dotProduct_transpose_mulVec]
  rw [sum_kernel C Z hi hz]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro w _
  rw [dotProduct_comm]

include hi hz in
/-- The bordered phase has exactly two copies of the constraint rank
in addition to the rank on the actual kernel. -/
theorem bordered_rank (M : Matrix (Fin n) (Fin n) K) :
    (fromBlocks M Cᵀ C 0).rank = 2*C.rank + (Zᵀ * M * Z).rank := by
  have hp : (1:ℤ) < Fintype.card K := by exact_mod_cast Fintype.one_lt_card
  have h := border_value M C
  rw [restricted_sum C Z hi hz,bil_zero,Fintype.card_fin,Fintype.card_fin,← pow_add] at h
  have he := (pow_right_strictMono₀ hp).injective h
  have h₁ := (fromBlocks M Cᵀ C 0).rank_le_card_width
  have h₂ := (Zᵀ * M * Z).rank_le_card_width
  have h₃ := rank_sum C
  rw [← hz,LinearMap.finrank_range_of_inj (f := Z.mulVecLin) hi,finrank_pi,Fintype.card_fin] at h₃
  rw [Fintype.card_sum,Fintype.card_fin] at h₁
  rw [Fintype.card_fin] at h₂
  omega

/-- This identifies both stratum variables in the frequency budget with
the ranks used in the tangent calculation. -/
theorem Family.stratum_iff (A : Family K n m g l) (p : Freq K n m)
    (hi : Function.Injective Z.mulVec)
    (hz : LinearMap.range Z.mulVecLin = LinearMap.ker (A.C p).mulVecLin) :
    A.stratum d r p ↔ Tangent.restrictedRank A.Y (A.D p.1 p.2) = d ∧
      (Zᵀ * A.M p.1 * Z).rank = r ∧ A.active p := by
  have h : (A.C p).rank = g + Tangent.restrictedRank A.Y (A.D p.1 p.2) := by
    rw [Family.C,joint_rank,A.independent.rank_matrix,Fintype.card_fin]
  rw [Family.stratum,Family.border,bordered_rank _ Z hi hz,h,Nat.add_left_cancel_iff]
  exact and_congr_right fun hd => by rw [hd,Nat.add_left_cancel_iff]

end TwistCompatibility.Elliptic.Boundary.EqNine
