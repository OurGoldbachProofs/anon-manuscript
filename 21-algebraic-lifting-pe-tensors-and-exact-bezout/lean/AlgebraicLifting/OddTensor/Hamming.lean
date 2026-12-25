import AlgebraicLifting.OddTensor.SylowCancellation
import AlgebraicLifting.OddTensor.Bridge

/-!
For every field and every order at least two, the first flattening of a diagonal
tensor has rank exactly its support size. This computes the full histogram over
finite fields.
-/
noncomputable section
namespace AlgebraicLifting.OddTensor

open Matrix MvPolynomial Finset
variable {A K : Type} {d r : ℕ}

open scoped Classical in
def diagonalTensor {R : Type} [Zero R] (t : A → R) (a : Fin (d+1) → A) : R :=
  if Pure a then t (a 0) else 0

theorem diagonalTensor_pure {R : Type} [Zero R] (t : A → R) (i : A) :
    diagonalTensor t (fun _ : Fin (d+1) => i) = t i := by
  simp [diagonalTensor, show Pure (fun _ : Fin (d+1) => i) from ⟨i, rfl⟩]

theorem diagonalTensor_invariant {R : Type} [Zero R]
    (G : Subgroup (Equiv.Perm (Fin (d+1)))) (t : A → R) :
    PositionInvariant G (diagonalTensor t) := by
  intro a g
  by_cases ha : Pure a
  · obtain ⟨i, rfl⟩ := ha
    rfl
  have hn : ¬ Pure (a ∘ g.val) :=
    fun h => ha (pure_of_mem_wordOrbit (mem_wordOrbit.mpr ⟨g, rfl⟩) h)
  simp [diagonalTensor, ha, hn]

variable [Field K]

theorem diagonalTensor_linear (a : Fin (d+1) → A) :
    (diagonalTensor (X : A → MvPolynomial A K) a).IsHomogeneous 1 := by
  unfold diagonalTensor
  split
  · exact isHomogeneous_X K _
  · exact isHomogeneous_zero A K _

theorem diagonalTensor_eval (t : A → K) :
    eval t ∘ diagonalTensor (X : A → MvPolynomial A K) =
      (diagonalTensor t : (Fin (d+1) → A) → K) := by
  funext a
  simp only [Function.comp_apply, diagonalTensor]
  split <;> simp

variable [Fintype A] [DecidableEq A] [DecidableEq K]

theorem diagonalTensor_rank [NeZero d] (t : A → K) :
    (flat (diagonalTensor t : (Fin (d+1) → A) → K)).rank = #{i | t i ≠ 0} := by
  classical
  let M := flat (diagonalTensor t : (Fin (d+1) → A) → K)
  let P : Matrix A (Fin d → A) K :=
    Matrix.of fun i b => if Pure (Fin.cons i b) then 1 else 0
  have h : M = Matrix.diagonal t * P := by
    ext i b
    simp [M, P, flat, diagonalTensor, Matrix.diagonal_mul, mul_ite]
  let u := fun i : A => fun _ : Fin d => i
  have e : M.submatrix id u = Matrix.diagonal t := by
    have iff (i j : A) : Pure (Fin.cons i (u j)) ↔ i = j := by
      constructor
      · rintro ⟨x, hx⟩
        have h0 : i = x := by simpa using congrFun hx 0
        have h1 : j = x := by simpa only [Fin.cons_succ, u] using congrFun hx (Fin.succ 0)
        exact h0.trans h1.symm
      · rintro rfl
        refine ⟨i, funext fun k => ?_⟩
        cases k using Fin.cases <;> simp [u]
    ext i j
    simp only [M, Matrix.submatrix_apply, flat, Matrix.of_apply, diagonalTensor, id_eq, iff,
      Fin.cons_zero, Matrix.diagonal_apply]
  rw [← Fintype.card_subtype, ← Matrix.rank_diagonal]
  change M.rank = _
  apply le_antisymm
  · rw [h]
    exact rank_mul_le_left _ _
  · exact e ▸ rank_submatrix_le M id u

variable [Fintype K]

def supportSet (t : A → K) : Finset A := univ.filter (fun i => t i ≠ 0)

theorem card_nonzero : Fintype.card {x : K // x ≠ 0} = Fintype.card K - 1 := by
  rw [Fintype.card_subtype_compl (fun x : K => x = 0), Fintype.card_subtype_eq]

theorem support_fiber_card (s : Finset A) :
    #{t : A → K | supportSet t = s} = (Fintype.card K - 1) ^ s.card := by
  let S := {t : A → K // supportSet t = s}
  have h (t : S) (i) : i ∈ s ↔ t.val i ≠ 0 := by
    have he := show i ∈ supportSet t.val ↔ t.val i ≠ 0 by simp [supportSet]
    rwa [t.property] at he
  let f : S → ↥s → {x : K // x ≠ 0} := fun t i => ⟨t.val i.val, (h t i.val).mp i.property⟩
  have hf : Function.Bijective f := by
    constructor
    · intro t y e
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ s
      · exact congrArg Subtype.val (congrFun e ⟨i, hi⟩)
      · exact (not_ne_iff.mp (mt (h t i).mpr hi)).trans (not_ne_iff.mp (mt (h y i).mpr hi)).symm
    · intro g
      let t := fun i => if hi : i ∈ s then (g ⟨i, hi⟩).val else 0
      have ht : supportSet t = s := by
        ext i
        by_cases h : i ∈ s
        · simp [supportSet, t, h, (g ⟨i, h⟩).property]
        · simp [supportSet, t, h]
      refine ⟨⟨t, ht⟩, funext fun i => Subtype.ext ?_⟩
      simp [f, t, i.property]
  rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.ofBijective f hf),
    Fintype.card_fun, Fintype.card_coe, card_nonzero]

theorem hamming_shell (A K : Type) [Fintype A] [DecidableEq A] [Field K] [Fintype K]
    [DecidableEq K] (r : ℕ) :
    #{t : A → K | (supportSet t).card = r} =
      (Fintype.card A).choose r * (Fintype.card K - 1) ^ r := by
  let S := univ.filter (fun t : A → K => (supportSet t).card = r)
  have h (t) (ht : t ∈ S) : supportSet t ∈ (univ : Finset A).powersetCard r :=
    mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp ht).2⟩
  have e := sum_fiberwise_of_maps_to h (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at e
  rw [← e, ← card_univ, ← card_powersetCard, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun s hs => ?_
  have hs' := (mem_powersetCard.mp hs).2
  have he : S.filter (fun t => supportSet t = s) = univ.filter (fun t : A → K => supportSet t = s) := by
    ext t
    simp only [S, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    exact fun h => (congrArg Finset.card h).trans hs'
  rw [he, support_fiber_card, hs']

/-- Hamming ball size, also when the radius exceeds the ambient dimension. -/
def hamming (q n r : ℕ) := ∑ k ∈ range (r + 1), n.choose k * (q - 1) ^ k

theorem diagonalTensor_count (A K : Type) [Fintype A] [DecidableEq A] [Field K] [Fintype K]
    [DecidableEq K] (d r : ℕ) [NeZero d] :
    #{t : A → K | (flat (diagonalTensor t : (Fin (d+1) → A) → K)).rank ≤ r} =
      hamming (Fintype.card K) (Fintype.card A) r := by
  simp only [diagonalTensor_rank]
  let S := univ.filter (fun t : A → K => (supportSet t).card ≤ r)
  have h (t) (ht : t ∈ S) : (supportSet t).card ∈ range (r+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp ht).2)
  have e := sum_fiberwise_of_maps_to h (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at e
  change S.card = _
  rw [← e, hamming]
  refine sum_congr rfl fun k hk => ?_
  rw [← hamming_shell A K k]
  congr 1
  ext t
  simp only [S, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  exact fun h => h.le.trans (Nat.le_of_lt_succ (mem_range.mp hk))

/-- The zero perturbation attains the Hamming count in the polynomial model. -/
theorem diagonalPencil_count (A K : Type) [Fintype A] [DecidableEq A] [Field K] [Fintype K]
    [DecidableEq K] (d r : ℕ) [NeZero d] :
    #{t : A → K | (flat (eval t ∘
      (diagonalTensor X : (Fin (d+1) → A) → MvPolynomial A K))).rank ≤ r} =
      hamming (Fintype.card K) (Fintype.card A) r := by
  simp only [diagonalTensor_eval]
  exact diagonalTensor_count A K d r

theorem hamming_one (q n : ℕ) : hamming q n 1 = 1 + n * (q - 1) := by
  simp [hamming, sum_range_succ]

theorem diagonalPencil_rank_one_count (A K : Type) [Fintype A] [DecidableEq A] [Field K]
    [Fintype K] [DecidableEq K] (d : ℕ) [NeZero d] :
    #{t : A → K | (flat (eval t ∘
      (diagonalTensor X : (Fin (d+1) → A) → MvPolynomial A K))).rank ≤ 1} =
      1 + Fintype.card A * (Fintype.card K - 1) := by
  rw [diagonalPencil_count, hamming_one]

end AlgebraicLifting.OddTensor
