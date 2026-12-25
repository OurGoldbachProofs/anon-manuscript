import AlgebraicLifting.OddTensor.BaseChange
import AlgebraicLifting.OddTensor.MergedCharts

/-! # Affine-linear families over finite fields -/
noncomputable section
namespace AlgebraicLifting.OddTensor
open MvPolynomial Matrix Finset
variable {A B K L : Type} [Field K] [Field L] [Fintype A] [Fintype B]
    {m p r k : ℕ} [CharP K p]

omit [Fintype B] in
theorem law_extension [Algebra K L] (M : Matrix A B (MvPolynomial A K))
    (hl : GeometricLaw M m) : GeometricLaw (baseChange L M) m := by
  intro E _ _ t
  let _ := Algebra.compHom E (algebraMap K L)
  let _ : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq' rfl
  have he : (baseChange L M).map (aeval t) = M.map (aeval t) := by
    ext i j
    exact aeval_map_algebraMap L t _
  rw [he]
  exact hl E t

variable [Finite K] [Fact p.Prime]

/-- The extension and its basis are chosen internally. -/
theorem subexponential (M : Matrix A B (MvPolynomial A K))
    (hd : ∀ i j, (M i j).totalDegree ≤ 1) (hm : p ∣ m) (hp : 0 < m) (hl : GeometricLaw M m)
    (hk : 0 < k) (hr : k*r ≤ Fintype.card A) :
    Nat.card (LowRank M r) ^ k ≤
      (k*r+1) ^ (Fintype.card A - k*r) * Nat.card K ^ (k^2*r) := by
  let _ : NeZero k := ⟨hk.ne'⟩
  let F := FiniteField.Extension K p k
  let _ := Fintype.ofFinite F
  let _ := charP_of_injective_ringHom (algebraMap K F).injective p
  let b := Module.finBasisOfFinrankEq K F (FiniteField.finrank_extension K p k)
  let N := baseChange F M
  let _ := Fintype.ofFinite (LowRank N (k*r))
  refine (powerCount M hd hk b).trans ?_
  rw [Nat.card_eq_fintype_card]
  have h := chartFree N (baseChange_degree M hd) Nat.one_pos hm hp (law_extension M hl)
    hr Finset.univ (fun t : LowRank N (k*r) => t.val) Subtype.val_injective
    (by simp) (fun t => t.property)
  rw [mul_one, card_univ, ← Nat.card_eq_fintype_card (α := F), FiniteField.natCard_extension,
    ← pow_mul, ← mul_assoc, ← sq] at h
  exact h

/-- An independent estimate with a row-set factor. It suffices for density
zero and does not use a degree theorem for singular varieties. -/
theorem affinePower (M : Matrix A B (MvPolynomial A K))
    (hd : ∀ i j, (M i j).totalDegree ≤ 1) (hm : p ∣ m) (hp : 0 < m) (hl : GeometricLaw M m)
    (hk : 0 < k) (r : ℕ) :
    Nat.card (LowRank M r) ^ k ≤
      ∑ i : Fin (k*r+1), rowCost (Fintype.card A) (Nat.card K ^ k) m 1 i := by
  classical
  let _ : NeZero k := ⟨hk.ne'⟩
  let F := FiniteField.Extension K p k
  let _ := Fintype.ofFinite F
  let _ := charP_of_injective_ringHom (algebraMap K F).injective p
  let b := Module.finBasisOfFinrankEq K F (FiniteField.finrank_extension K p k)
  let N := baseChange F M
  let _ := Fintype.ofFinite (LowRank N (k*r))
  refine (powerCount M hd hk b).trans ?_
  rw [Nat.card_eq_fintype_card]
  have law (x : A → F) : DiagLaw (atPoint N x) x m := by
    have hh := law_extension (L := F) M hl F x
    rw [aeval_eq_eval] at hh
    exact hh
  have h := mergedBound N (baseChange_degree M hd) hm hp univ
    (fun t : LowRank N (k*r) => t.val) Subtype.val_injective (by simp)
    (fun t => law _) (fun t => t.property)
  rw [card_univ,← Nat.card_eq_fintype_card (α := F),FiniteField.natCard_extension] at h
  exact h

theorem rowCost_sum_bound {n q : ℕ} (hn : 0 < n) (hq : 0 < q) (m r : ℕ) :
    ∑ i : Fin (r+1), rowCost n q m 1 i ≤
      (r+1) * q^r * n^r * (1 + m*r)^n := by
  have H (i : Fin (r+1)) : rowCost n q m 1 i ≤ n^r * (q^r * (1+m*r)^n) := by
    unfold rowCost
    rw [mul_one]
    have hi := Nat.le_of_lt_succ i.isLt
    apply Nat.mul_le_mul ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right hn hi))
    apply Nat.mul_le_mul (Nat.pow_le_pow_right hq hi)
    exact (Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _) _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))
  refine (sum_le_sum (s := univ) fun i _ => H i).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  ring

end AlgebraicLifting.OddTensor
