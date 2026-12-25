import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace HigherDimSmallPoints

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The columns may span only the linear span of a subvariety.
A nonzero test at any tuple in the spans survives on the original grid. -/
theorem replaceSlots [DecidableEq ι] (P : MultilinearMap (RingHom.id K) (fun _ : ι => V) K)
    (S : ι → Set V) (x : ι → V)
    (hs : ∀ i, x i ∈ Submodule.span K (S i)) (hx : P x ≠ 0)
    (t : Finset ι) :
    ∃ y, P y ≠ 0 ∧ (∀ i ∈ t, y i ∈ S i) ∧ ∀ i ∉ t, y i = x i := by
  induction t using Finset.induction_on with
  | empty => exact ⟨x, hx, by simp, by simp⟩
  | @insert i t hi ih =>
    obtain ⟨y, hy, hyt, hyc⟩ := ih
    have hgood : ∃ z ∈ S i, P (Function.update y i z) ≠ 0 := by
      by_contra! hall
      have hk : Submodule.span K (S i) ≤ LinearMap.ker (P.toLinearMap y i) :=
        Submodule.span_le.mpr fun z hz => LinearMap.mem_ker.mpr (hall z hz)
      have he := LinearMap.mem_ker.mp (hk (hs i))
      rw [MultilinearMap.toLinearMap_apply, ← hyc i hi, Function.update_eq_self] at he
      exact hy he
    obtain ⟨z, hz, hn⟩ := hgood
    refine ⟨_, hn, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hmem
      · simpa using hz
      · have hji : j ≠ i := by rintro rfl; exact hi hmem
        rw [Function.update_of_ne hji]
        exact hyt j hmem
    · intro j hj
      have hji : j ≠ i := by rintro rfl; exact hj (Finset.mem_insert_self _ _)
      rw [Function.update_of_ne hji]
      exact hyc j fun ht => hj (Finset.mem_insert_of_mem ht)

/-- A scalar polynomial on m Veronese blocks vanishing on the entire grid
forces one factor to fail the indicated interpolation test. -/
theorem productDefect [Fintype ι] (P : MultilinearMap (RingHom.id K) (fun _ : ι => V) K)
    (S : ι → Set V) (x : ι → V) (hx : P x ≠ 0)
    (bad : ∀ y, (∀ i, y i ∈ S i) → P y = 0) :
    ∃ i, x i ∉ Submodule.span K (S i) := by
  classical
  by_contra! hs
  obtain ⟨y, hy, hyt, _⟩ := replaceSlots P S x hs hx Finset.univ
  exact hy (bad y fun i => hyt i (Finset.mem_univ i))

/-- Selection with a uniform total height budget outside an arbitrary
multilinear exceptional equation. -/
theorem heightDefect [Fintype ι] (P : MultilinearMap (RingHom.id K) (fun _ : ι => V) K)
    (S : Set V) (h : V → ℝ) (x : ι → V) (hx : P x ≠ 0) (L C : ℝ)
    (cost : C < Fintype.card ι * L)
    (bound : ∀ y, (∀ i, y i ∈ S) → P y ≠ 0 → ∑ i, h (y i) ≤ C) :
    ∃ i, x i ∉ Submodule.span K {v ∈ S | L ≤ h v} := by
  apply productDefect P (fun _ => {v ∈ S | L ≤ h v}) x hx
  intro y hy
  by_contra hn
  have hs : ∑ _i : ι, L ≤ ∑ i, h (y i) :=
    Finset.sum_le_sum fun i _ => (hy i).2
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  exact (not_lt_of_ge (hs.trans (bound y (fun i => (hy i).1) hn))) cost

/-- A rank-one tensor can be nonzero on ambient space while vanishing
identically on a product of lines. -/
theorem lineObstruction {κ : Type*} [Fintype κ] [Nonempty κ] (a : κ → K × K)
    (ha : ∀ i, (a i).2 = 0) :
    (∏ i, (a i).2) = 0 ∧ (∏ _i : κ, (1 : K)) ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty κ›
  exact ⟨Finset.prod_eq_zero (Finset.mem_univ i) (ha i), by simp⟩

#print axioms replaceSlots
#print axioms productDefect
#print axioms heightDefect
#print axioms lineObstruction
end HigherDimSmallPoints
