import Char2Symplectic.HermPivot

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Hermitian
open Matrix
open scoped Classical symmDiff

variable {ι K : Type*}

/-- The second index may equal the first, giving a singleton move. -/
def ExchangeLaw (P : Set ι → Prop) : Prop :=
  ∀ ⦃X Y⦄, P X → P Y → ∀ i ∈ X ∆ Y, ∃ j ∈ X ∆ Y, P (X ∆ ({i, j} : Set ι))

variable [Fintype ι] [DecidableEq ι] [Field K]

theorem feasible_reindex {H : Matrix ι ι K} {X : Set ι}
    {α : Type*} [DecidableEq α] [Fintype α] (e : α ≃ X) :
    Feasible H X ↔ (H.submatrix (fun i => (e i).val) (fun i => (e i).val)).det ≠ 0 := by
  unfold Feasible
  rw [← det_reindex_self e.symm]
  rfl

theorem singleton_feasible {H : Matrix ι ι K} {i : ι} (hi : H i i ≠ 0) :
    Feasible H {i} := by
  let e : Unit ≃ ({i} : Set ι) := Equiv.ofUnique _ _
  rw [feasible_reindex e, det_unique]
  exact hi

def pairIndex (i j : ι) (h : i ≠ j) : Fin 2 ≃ ({i,j} : Set ι) where
  toFun k := if k = 0 then ⟨i, by simp⟩ else ⟨j, by simp⟩
  invFun k := if k.val = i then 0 else 1
  left_inv := by
    intro k
    fin_cases k <;> simp [h.symm]
  right_inv := by
    rintro ⟨k,hk⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    rcases hk with rfl | rfl <;> simp [h.symm]

variable [StarRing K]

theorem pair_feasible {H : Matrix ι ι K} (h : H.IsHermitian) {i j : ι}
    (hi : H i i = 0) (hij : H i j ≠ 0) : Feasible H {i,j} := by
  have hd : i ≠ j := fun h' => hij (h' ▸ hi)
  have hji : H j i ≠ 0 := by rw [← h.apply j i]; exact star_ne_zero.mpr hij
  rw [feasible_reindex (pairIndex i j hd), det_fin_two]
  change H i i * H j j - H i j * H j i ≠ 0
  simp [hi, hij, hji]

theorem small_move {H : Matrix ι ι K} (h : H.IsHermitian)
    {X : Set ι} (hX : Feasible H X) {i : ι} (hi : i ∈ X) :
    ∃ j ∈ X, Feasible H {i,j} := by
  by_cases hz : H i i = 0
  · have ht : ∃ j ∈ X, H i j ≠ 0 := by
      by_contra! he
      exact hX (det_eq_zero_of_row_eq_zero (⟨i, hi⟩ : X) fun j => he j.val j.property)
    obtain ⟨j, hj, hij⟩ := ht
    exact ⟨j, hj, pair_feasible h hz hij⟩
  · exact ⟨i, hi, by simpa using singleton_feasible hz⟩

theorem exchange {H : Matrix ι ι K} (h : H.IsHermitian) : ExchangeLaw (Feasible H) := by
  intro X Y hX hY i hi
  have ht : Feasible (signedRows (pivot H X) X) (X ∆ Y) := by
    rw [sign_preserves, pivot_twist hX, symmDiff_symmDiff_cancel_left]
    exact hY
  obtain ⟨j, hj, hij⟩ := small_move (signed_pivot_hermitian h hX) ht hi
  rw [sign_preserves, pivot_twist hX] at hij
  exact ⟨j, hj, hij⟩

end Char2Symplectic.Hermitian
