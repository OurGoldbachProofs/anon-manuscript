import AlonTarsiAndRotaBasisSystems.AtrDriskoPivot

/-!
# Irrevocable choices of input permutations

The future inputs are represented by determinants of their coefficient
matrices. Expanding exactly one such determinant allows the next row to be
selected after its vectors are revealed. Only the wiring and the linear
operators must be known in advance.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Atr.Drisko

noncomputable section

variable {n m : ℕ} {K : Type*} [Field K]

def factor (W : Ports n m) (A : Edges n m K) (S : Finset (Fin n))
    (B : Fin n → Square m K) (σ ρ : Palette n m) (i : Fin n) : K :=
  if i ∈ S then ∏ l, (collect W A ρ i * B i) l (σ i l)
  else (collect W A ρ i).det

def score (W : Ports n m) (A : Edges n m K) (S : Finset (Fin n))
    (B : Fin n → Square m K) (σ : Palette n m) : K :=
  ∑ ρ : Palette n m, parity K ρ * ∏ i, factor W A S B σ ρ i

variable {W : Ports n m} {A : Edges n m K} {S : Finset (Fin n)}
    {B : Fin n → Square m K} {σ : Palette n m}

theorem score_end (W : Ports n m) (A : Edges n m K) (B : Fin n → Square m K)
    (σ : Palette n m) :
    score W A Finset.univ B σ = ∏ j, (receive W A B σ j).det := by
  rw [score, expand_rows]
  simp only [transfer_product, factor, Finset.mem_univ, ite_true]

theorem score_local {D : Fin n → Square m K} {τ : Palette n m}
    (h : ∀ i ∈ S, B i = D i) (g : ∀ i ∈ S, σ i = τ i) :
    score W A S B σ = score W A S D τ := by
  apply Finset.sum_congr rfl
  intro ρ _
  refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
  unfold factor
  split
  · rename_i hi
    rw [h i hi, g i hi]
  rfl

theorem one_input {i : Fin n} (ρ : Palette n m) (X : Square m K)
    (t : Equiv.Perm (Fin m)) :
    (∏ j, factor W A (insert i S) (Function.update B i X) (Function.update σ i t) ρ j) =
    (∏ l, (collect W A ρ i * X) l (t l)) *
      ∏ j ∈ Finset.univ.erase i, factor W A S B σ ρ j := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp [factor]
  apply Finset.prod_congr rfl
  intro j hj
  have hji := (Finset.mem_erase.mp hj).1
  simp [factor, hji]

theorem score_step {i : Fin n} (hi : i ∉ S) (B : Fin n → Square m K)
    (σ : Palette n m) (X : Square m K) :
    (∑ t : Equiv.Perm (Fin m), ((Equiv.Perm.sign t : ℤ) : K) *
      score W A (insert i S) (Function.update B i X) (Function.update σ i t)) =
    score W A S B σ * X.det := by
  unfold score
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [← Finset.mul_prod_erase _ (factor W A S B σ ρ) (Finset.mem_univ i)]
  have hf : factor W A S B σ ρ i = (collect W A ρ i).det := ite_eq_right hi
  rw [hf]
  have hd : (∑ t : Equiv.Perm (Fin m), ((Equiv.Perm.sign t : ℤ) : K) *
      ∏ l, (collect W A ρ i * X) l (t l)) = (collect W A ρ i).det * X.det := by
    rw [← Matrix.det_mul, ← Matrix.det_transpose, Matrix.det_apply']
    rfl
  let Y := ∏ j ∈ Finset.univ.erase i, factor W A S B σ ρ j
  calc
    _ = (∑ t : Equiv.Perm (Fin m), ((Equiv.Perm.sign t : ℤ) : K) *
          ∏ l, (collect W A ρ i * X) l (t l)) * (parity K ρ * Y) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [one_input (i := i) (S := S)]
        dsimp only [Y]
        ac_rfl
    _ = _ := by rw [hd]; dsimp only [Y]; ac_rfl

/-- For every choice of the next input and every newly revealed basis,
one permutation keeps the certificate nonzero. No earlier choice is revised. -/
theorem arrive (h : score W A S B σ ≠ 0) {i : Fin n} (hi : i ∉ S)
    (X : Square m K) (hx : X.det ≠ 0) :
    ∃ t, score W A (insert i S) (Function.update B i X) (Function.update σ i t) ≠ 0 := by
  have hn := mul_ne_zero h hx
  rw [← score_step hi] at hn
  obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  exact ⟨t, right_ne_zero_of_mul ht⟩

theorem choose_prefix (h : score W A ∅ B 1 ≠ 0) (hb : ∀ i ∈ S, (B i).det ≠ 0) :
    ∃ σ, score W A S B σ ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, h⟩
  | @insert i S hi ih =>
    obtain ⟨τ,hτ⟩ := ih (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    obtain ⟨t,ht⟩ := arrive hτ hi (B i) (hb i (Finset.mem_insert_self _ _))
    rw [Function.update_eq_self] at ht
    exact ⟨_,ht⟩

theorem Pivot.start {A : EdgeData m K} {w : Fin (m + 1) → ℕ} (h : Pivot A w)
    (ht : (coversSum m (neighbors (offDiagonal m)) : K) ≠ 0)
    (B : Fin (m + 1) → Square (m + 1) K) : score (grid m) A ∅ B 1 ≠ 0 := by
  have he : score (grid m) A ∅ B 1 = contraction A := by
    simp [score, factor, contraction]
  rw [he, h.equal reference_pivot, reference_contraction]
  exact mul_ne_zero (((Equiv.Perm.sign (offDiagonal m)).isUnit.map (Int.castRingHom K)).ne_zero) ht

theorem Pivot.universal {A : EdgeData m K} {w : Fin (m + 1) → ℕ} (h : Pivot A w)
    (ht : (coversSum m (neighbors (offDiagonal m)) : K) ≠ 0)
    (B : Fin (m + 1) → Square (m + 1) K) (hb : ∀ i, i ≠ 0 → (B i).det ≠ 0) :
    ∃ σ : Paint m, ∀ X : Square (m+1) K, X.det ≠ 0 → ∃ τ : Paint m,
      (∀ i, i ≠ 0 → τ i = σ i) ∧ ∀ j,
      (receive (grid m) A (Function.update B 0 X) τ j).det ≠ 0 := by
  let S := (Finset.univ : Finset (Fin (m+1))).erase 0
  obtain ⟨σ,hσ⟩ := choose_prefix (S := S) (h.start ht B)
    (fun i hi => hb i (Finset.mem_erase.mp hi).1)
  refine ⟨σ, fun X hx => ?_⟩
  obtain ⟨t,ht⟩ := arrive hσ (Finset.notMem_erase _ _) X hx
  rw [Finset.insert_erase (Finset.mem_univ 0), score_end] at ht
  exact ⟨_,fun _ hi => Function.update_of_ne hi _ _,fun j =>
    Finset.prod_ne_zero_iff.mp ht j (Finset.mem_univ _)⟩

end

end Atr.Drisko
