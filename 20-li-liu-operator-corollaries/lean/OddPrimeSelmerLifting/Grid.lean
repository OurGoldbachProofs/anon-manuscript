import OddPrimeSelmerLifting.Pencil
import OddPrimeSelmerLifting.ScalarExtension

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddPrimeSelmerLifting

open Matrix Finset
variable {K L I J : Type} [Field K] [Field L] {k : ℕ}

def pencil (A : Matrix I J L) (u : Fin k → I → L) (v : Fin k → J → L)
    (z : Fin k → L) := A + ∑ i, z i • vecMulVec (u i) (v i)

theorem pencil_succ (A : Matrix I J L) (u : Fin (k+1) → I → L)
    (v : Fin (k+1) → J → L) (z : Fin (k+1) → L) :
    pencil A u v z =
      slide (pencil A (u ∘ Fin.succ) (v ∘ Fin.succ) (z ∘ Fin.succ)) (u 0) (v 0) (z 0) := by
  simp only [pencil, slide, Fin.sum_univ_succ, Function.comp_apply]
  rw [add_comm (z 0 • _), add_assoc]

theorem map_pencil (ι : K →+* L) (A : Matrix I J K)
    (u : Fin k → I → K) (v : Fin k → J → K) (z : Fin k → K) :
    (pencil A u v z).map ι =
      pencil (A.map ι) (fun i => ι ∘ u i) (fun i => ι ∘ v i) (ι ∘ z) := by
  ext i j
  simp [pencil, Matrix.sum_apply, vecMulVec_apply]

variable [Fintype K] [Fintype J]

theorem one_coordinate (ι : K →+* L) (A : Matrix I J L) (u : I → L)
    (v : J → L) (z : L) {r : ℕ} (h : r ≤ (slide A u v z).rank) :
    Fintype.card K - 1 ≤ ∑ x : K, if r ≤ (slide A u v (ι x)).rank then 1 else 0 := by
  classical
  have he : ∃ y : K, ∀ x, x ≠ y → r ≤ (slide A u v (ι x)).rank := by
    by_cases hall : ∀ x, r ≤ (slide A u v (ι x)).rank
    · exact ⟨0, fun x _ => hall x⟩
    push Not at hall
    obtain ⟨y, hy⟩ := hall
    refine ⟨y, fun x hxy => ?_⟩
    exact (le_max_iff.mp (h.trans (two_values A u v (ι.injective.ne hxy) z))).resolve_right
      (not_le.mpr hy)
  obtain ⟨y,hy⟩ := he
  calc
    _ = ∑ _x ∈ univ.erase y, (1 : ℕ) := by simp [card_erase_of_mem]
    _ ≤ ∑ x ∈ univ.erase y, if r ≤ (slide A u v (ι x)).rank then 1 else 0 := by
      apply sum_le_sum
      intro x hx
      rw [ite_eq_left (hy x (mem_erase.mp hx).1)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (by intros; exact Nat.zero_le _)

/-- All directions may overlap. No restriction on total degree or on k. -/
theorem grid_bound (ι : K →+* L) (A : Matrix I J L)
    (u : Fin k → I → L) (v : Fin k → J → L) (z : Fin k → L) {r : ℕ}
    (h : r ≤ (pencil A u v z).rank) :
    (Fintype.card K - 1)^k ≤
      ∑ x : Fin k → K, if r ≤ (pencil A u v (ι ∘ x)).rank then 1 else 0 := by
  classical
  induction k generalizing A with
  | zero =>
    simp [pencil] at h
    simp [pencil, h]
  | succ k ih =>
    rw [pencil_succ] at h
    let B := pencil A (u ∘ Fin.succ) (v ∘ Fin.succ)
    let w := z ∘ Fin.succ
    let C := slide A (u 0) (v 0) (z 0)
    have hc (y : Fin k → L) :
        pencil C (u ∘ Fin.succ) (v ∘ Fin.succ) y = slide (B y) (u 0) (v 0) (z 0) := by
      unfold C B pencil slide
      rw [add_assoc, add_assoc, add_comm (z 0 • _)]
    have h' : r ≤ (pencil C (u ∘ Fin.succ) (v ∘ Fin.succ) w).rank := by
      rw [hc]; exact h
    have ind := ih C (u ∘ Fin.succ) (v ∘ Fin.succ) w h'
    rw [pow_succ, ← (Fin.consEquiv (fun _ : Fin (k+1) => K)).sum_comp,
      Fintype.sum_prod_type_right]
    apply (Nat.mul_le_mul_right _ ind).trans
    rw [sum_mul]
    apply sum_le_sum
    intro x _
    rw [hc]
    split
    next hx =>
      rw [one_mul]
      apply (one_coordinate ι (B (ι ∘ x)) (u 0) (v 0) (z 0) hx).trans
      apply sum_le_sum
      intro t _
      rw [pencil_succ]
      simp [Fin.consEquiv_apply, B, Function.comp_def]
    next => simp

variable [Fintype I]

theorem descent_count (ι : K →+* L) (A : Matrix I J K)
    (u : Fin k → I → K) (v : Fin k → J → K) (z : Fin k → L) {r : ℕ}
    (h : r ≤ (pencil (A.map ι) (fun i => ι ∘ u i) (fun i => ι ∘ v i) z).rank) :
    (Fintype.card K - 1)^k ≤
      #{x : Fin k → K | r ≤ (pencil A u v x).rank} := by
  have b := grid_bound ι _ _ _ _ h
  simp_rw [← map_pencil, extension_rank] at b
  simpa only [Finset.sum_boole, Nat.cast_id] using b

end OddPrimeSelmerLifting
