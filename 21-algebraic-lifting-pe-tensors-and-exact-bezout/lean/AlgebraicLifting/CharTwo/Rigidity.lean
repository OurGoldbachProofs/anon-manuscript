import AlgebraicLifting.CharTwo.Cover
import AlgebraicLifting.CharTwo.Costs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.CharTwo.Transfer
open Matrix MvPolynomial
variable {ι K : Type} [Fintype ι] [Field K]

/-- The odd characteristic family factors through two coordinates. -/
theorem oddExample (h : (2 : K) ≠ 0) (x : ι → K) :
    let M := Matrix.of fun i j => (x i + x j) / 2
    Mᵀ = M ∧ (∀ i, M i i = x i) ∧ M.rank ≤ 2 := by
  intro M
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp [M, add_comm]
  · intro i
    simp [M, ← two_mul, h]
  · let X : Matrix ι (Fin 2) K := Matrix.of fun i => ![x i, 1]
    let Y : Matrix (Fin 2) ι K := Matrix.of fun i j => ![(2 : K)⁻¹, x j / 2] i
    have he : M = X * Y := by
      ext i j
      simp [M, X, Y, Matrix.mul_apply, Fin.sum_univ_two, add_mul, div_eq_mul_inv]
    rw [he]
    exact (rank_mul_le_left _ _).trans (by simpa using X.rank_le_card_width)

namespace Family
variable [DecidableEq ι] [CharP K 2] [Fintype K] {D : ℕ} (A : Family ι K D)

theorem bound (r : ℕ) (hn : r ≤ Fintype.card ι) {S : Type} [Fintype S]
    (g : S → ι → K) (hg : Function.Injective g) (hr : ∀ s, (A.val (g s)).rank ≤ r) :
    Fintype.card S ≤ (Fintype.card ι).choose r * Fintype.card K ^ r *
      (2*r*D+1) ^ (Fintype.card ι - r) := by
  classical
  induction r generalizing S with
  | zero =>
    have hsub : Subsingleton S := by
      constructor
      intro s t
      apply hg
      have hb (i : S) : A.BasisAt ∅ (g i) := by
        obtain ⟨P,hp,he⟩ := principal _ (A.symmetric (g i))
        have heq := Finset.card_eq_zero.mp (hp.trans (Nat.eq_zero_of_le_zero (hr i)))
        subst P
        exact ⟨hp,he⟩
      funext j
      exact A.uniqueOutside (hb s) (hb t) (A.pivotFixed (Or.inr (by simp)) (Finset.Subset.refl ∅) (by simp)) (by simp) j (by simp)
    simpa using Fintype.card_le_one_iff_subsingleton.mpr hsub
  | succ k ih =>
    by_cases h : D = 0 ∨ k = 0
    · have he : (k+1+1)*D = 2*(k+1)*D := by rcases h with h|h <;> simp [h]
      rw [← he]
      exact A.coverBound g hg _ hn hr (fun _ => Or.inr (by omega))
    let n := Fintype.card ι
    let c := n - (k+1)
    let q := Fintype.card K
    let b := 2*(k+1)*D+1
    by_cases ht : q^c ≤ n.choose (k+1)*b^c
    · refine (Fintype.card_le_of_injective g hg).trans ?_
      rw [Fintype.card_fun]
      change q^n ≤ n.choose (k+1)*q^(k+1)*b^c
      conv_lhs => rw [show n = k+1+c from (Nat.add_sub_of_le hn).symm, pow_add]
      rw [mul_comm (n.choose _), mul_assoc]
      exact Nat.mul_le_mul_left _ ht
    have hc : 0 < c := by
      by_contra! hz
      have he : n = k+1 := by unfold c at hz; unfold n at *; omega
      simp [Nat.eq_zero_of_le_zero hz,he] at ht
    let p (s : S) := (A.val (g s)).rank ≤ k
    have hl := ih (by omega) (fun s : {s // p s} => g s)
      (hg.comp Subtype.val_injective) (fun s => s.property)
    have hh := A.coverBound (fun s : {s // ¬p s} => g s) (hg.comp Subtype.val_injective)
      (k+1) hn (fun s => hr s) (fun s => Or.inl <|
        (hr s).antisymm (Nat.lt_of_not_ge s.property))
    have htot : Fintype.card S = Fintype.card {s // p s} + Fintype.card {s // ¬p s} := by
      rw [Fintype.card_subtype_compl, Nat.add_sub_of_le (Fintype.card_subtype_le _)]
    rw [htot]
    refine (Nat.add_le_add hl hh).trans ?_
    rw [show Fintype.card ι-k = c+1 by unfold c n; omega]
    exact mergeCosts hn (rfl : c = n-(k+1)) (by positivity)
      (manyValues hn rfl hc (lt_of_not_ge ht)) (degreesFit (by omega) (by omega) hc)

/-- Includes every lower stratum. Only the off-diagonal entries have a degree limit. -/
theorem diagonalRigidity (r : ℕ) (hn : r ≤ Fintype.card ι) :
    Nat.card {x // (A.val x).rank ≤ r} ≤ (Fintype.card ι).choose r *
      (2*r*D+1) ^ (Fintype.card ι-r) * Fintype.card K ^ r := by
  classical
  rw [Nat.card_eq_fintype_card, mul_right_comm]
  exact A.bound r hn Subtype.val Subtype.val_injective (fun x => x.property)

end Family
end AlgebraicLifting.CharTwo.Transfer
