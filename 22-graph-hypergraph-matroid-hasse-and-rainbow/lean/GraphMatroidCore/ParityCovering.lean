import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Derivative

namespace GraphMatroid
open Matrix Finset Equiv Polynomial
variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

/-- Involutions encode unordered pairs and singletons. -/
def coverWeight (M : Matrix I I R) :=
  ∑ σ : Perm I with σ⁻¹ = σ, ∏ i, M (σ i) i

theorem cancelPairs [CharP R 2] (w : I → R) (s : I → I)
    (h : ∀ i, s (s i) = i) (e : ∀ i, w (s i) = w i) :
    ∑ i, w i = ∑ i with s i = i, w i := by
  classical
  rw [← sum_filter_add_sum_filter_not univ (fun i => s i = i) w]
  suffices (∑ i with ¬ s i = i, w i) = 0 by rw [this, add_zero]
  apply sum_involution (fun i _ => s i)
  · intro i _
    rw [e, CharTwo.add_self_eq_zero]
  · exact fun i hi _ => (mem_filter.mp hi).2
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _, fun he => (mem_filter.mp hi).2 ((h i).symm.trans he).symm⟩
  · exact fun i _ => h i

theorem detCover [CharP R 2] (M : Matrix I I R) (hs : M.IsSymm) :
    M.det = coverWeight M := by
  rw [det_apply']
  calc
    _ = ∑ σ : Perm I, ∏ i, M (σ i) i := by
      apply sum_congr rfl
      intro σ _
      rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h, CharTwo.neg_eq]
    _ = _ := by
      apply cancelPairs _ (fun σ : Perm I => σ⁻¹) inv_inv
      intro σ
      rw [← Equiv.prod_comp σ (fun i => M (σ⁻¹ i) i)]
      exact prod_congr rfl fun i _ => by simp [hs.apply i (σ i)]

def spike (M : Matrix I I R) (d v : I → R) (s : Finset I) : Matrix I I R :=
  Matrix.of fun i j => M i j + if i ∈ s then d i * v j else 0

omit [Fintype I] in
theorem spikeInsert (M : Matrix I I R) (d v : I → R) (s : Finset I) (i : I) (hi : i ∉ s) :
    spike M d v (insert i s) =
      (spike M d v s).updateRow i (spike M d v s i + d i • v) := by
  ext a b
  by_cases h : a = i
  · subst a
    simp [spike, hi]
  · simp [spike, h]

theorem pinSpike (M : Matrix I I R) (d v : I → R) (s : Finset I) (i : I) (hi : i ∉ s) :
    ((spike M d v s).updateRow i v).det = (M.updateRow i v).det := by
  induction s using Finset.induction_on with
  | empty => simp [show spike M d v ∅ = M by ext; simp [spike]]
  | @insert j s hj ih =>
    have hn : j ≠ i := fun e => hi (e ▸ mem_insert_self _ _)
    rw [spikeInsert _ _ _ _ j hj, updateRow_comm _ hn]
    have he := det_updateRow_add_smul_self ((spike M d v s).updateRow i v) hn (d j)
    rw [updateRow_ne hn, updateRow_self] at he
    rw [he, ih (fun h => hi (mem_insert_of_mem h))]

theorem rankOneDet (M : Matrix I I R) (d v : I → R) (s : Finset I) :
    (spike M d v s).det = M.det + ∑ i ∈ s, d i * (M.updateRow i v).det := by
  induction s using Finset.induction_on with
  | empty => simp [show spike M d v ∅ = M by ext; simp [spike]]
  | @insert i s hi ih =>
    rw [spikeInsert _ _ _ _ i hi, det_updateRow_add, updateRow_eq_self, det_updateRow_smul,
      pinSpike _ _ _ _ _ hi, ih, sum_insert hi, add_assoc, add_comm _ (d i * _)]

theorem detDerivative (M : Matrix I I R[X]) :
    derivative M.det = ∑ i, ∑ j, M.adjugate i j * derivative (M j i) := by
  calc
    _ = ∑ i, (M.updateCol i (fun j => derivative (M j i))).det := by
      rw [det_apply', derivative_sum]
      simp_rw [derivative_mul, derivative_intCast, zero_mul, zero_add,
        derivative_prod_finset, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [det_apply']
      apply sum_congr rfl
      intro σ _
      congr 1
      rw [← prod_erase_mul _ (fun j => (M.updateCol i (fun k => derivative (M k i))) (σ j) j)
        (mem_univ i), updateCol_self]
      congr 1
      apply prod_congr rfl
      intro j hj
      rw [updateCol_ne (mem_erase.mp hj).1]
    _ = _ := by
      apply sum_congr rfl
      intro i _
      rw [← cramer_apply, cramer_eq_adjugate_mulVec]
      rfl

theorem sameDiagonal [CharP R 2] (F G : I → I → R)
    (fs : ∀ i j, F i j = F j i) (gs : ∀ i j, G i j = G j i)
    (e : ∀ i, F i i = G i i) :
    ∑ i, ∑ j, F i j = ∑ i, ∑ j, G i j := by
  rw [← Fintype.sum_prod_type (fun ij : I × I => F ij.1 ij.2),
    ← Fintype.sum_prod_type (fun ij : I × I => G ij.1 ij.2)]
  rw [cancelPairs _ Prod.swap Prod.swap_swap (fun ij => fs _ _),
    cancelPairs (fun ij : I × I => G ij.1 ij.2) Prod.swap Prod.swap_swap (fun ij => gs _ _)]
  apply sum_congr rfl
  rintro ⟨i, j⟩ h
  have hji : j = i := congrArg Prod.fst (mem_filter.mp h).2
  subst j
  exact e i

/-- A polynomial path with the prescribed diagonal derivative. -/
theorem coverLift [CharP R 2] (M : Matrix I I R[X]) (hs : M.IsSymm)
    (d : I → R[X]) (hd : ∀ i, derivative (M i i) = d i * d i) (u : R[X]) :
    coverWeight (spike M (fun i => u * d i) d univ) = M.det + u * derivative M.det := by
  have hs' : (spike M (fun i => u * d i) d univ).IsSymm := by
    ext i j : 1
    simp only [transpose_apply, spike, of_apply, mem_univ, ite_true]
    rw [hs.apply j i, mul_assoc, mul_comm (d j), ← mul_assoc]
  rw [← detCover _ hs', rankOneDet, detDerivative, mul_sum]
  congr 1
  calc
    _ = ∑ i, ∑ j, u * (M.adjugate i j * (d j * d i)) := by
      apply sum_congr rfl
      intro i _
      rw [← det_transpose, ← updateCol_transpose, ← cramer_apply, cramer_eq_adjugate_mulVec,
        hs.eq, mulVec, dotProduct, mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by
      simp_rw [mul_sum]
      apply sameDiagonal
      · intro i j
        rw [hs.adjugate.apply i j, mul_comm (d j)]
      · intro i j
        rw [hs.adjugate.apply i j, hs.apply j i]
      · intro i
        rw [hd]

end GraphMatroid
