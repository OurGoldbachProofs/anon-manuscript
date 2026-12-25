import Char2Symplectic.Cubic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Cubic
open Matrix Transfer
variable {I κ F : Type} [Field F] [CharP F 2] [Fintype F]

def split (B : Matrix I I F) (s t : F) := s • (B - piece B) + t • piece B

theorem splitSym (B : Matrix I I F) (hb : Bᵀ = B) (s t : F) :
    (split B s t)ᵀ = split B s t := by
  simp [split,piece,transpose_vecMulVec,hb]

variable [Fintype I]

theorem preserve (A B : Matrix I I F) (ha : Aᵀ = A) (hb : Bᵀ = B)
    (hr : B.rank < Fintype.card F) (s t : F) :
    ∃ u : F, (A + split B s t).rank ≤ (A + u • B).rank := by
  classical
  obtain ⟨P,hp,hd⟩ := principal (A + split B s t) (by rw [transpose_add,ha,splitSym _ hb])
  let e := (Subtype.val : ↥P → I)
  have eq : (A + split B s t).submatrix e e =
      A.submatrix e e + s • (B.submatrix e e - piece (B.submatrix e e)) +
        t • piece (B.submatrix e e) := by
    rw [add_assoc]
    rfl
  change ((A + split B s t).submatrix e e).det ≠ 0 at hd
  rw [eq] at hd
  obtain ⟨u,hu⟩ := merge _ _ (by rw [transpose_submatrix,ha])
    (by rw [transpose_submatrix,hb]) (lt_of_le_of_lt (B.rank_submatrix_le e e) hr) _ _ hd
  exact ⟨u, by simpa only [Fintype.card_coe,hp] using minor_le (A + u • B) e hu⟩

theorem mergeAll (A : Matrix I I F) (ha : Aᵀ = A) (B : κ → Matrix I I F)
    (hb : ∀ i, (B i)ᵀ = B i) (hr : ∀ i, (B i).rank < Fintype.card F)
    (s t : κ → F) (S : Finset κ) :
    ∃ b : κ → F, (A + ∑ i ∈ S, split (B i) (s i) (t i)).rank ≤
      (A + ∑ i ∈ S, b i • B i).rank := by
  classical
  induction S using Finset.induction_on generalizing A with
  | empty => exact ⟨0, by simp⟩
  | @insert i S hi ih =>
    let T := A + ∑ j ∈ S, split (B j) (s j) (t j)
    have ht : Tᵀ = T := by
      unfold T
      rw [transpose_add,transpose_sum,ha]
      simp_rw [fun j => splitSym _ (hb j) (s j) (t j)]
    obtain ⟨u,hu⟩ := preserve T (B i) ht (hb i) (hr i) (s i) (t i)
    obtain ⟨b,h⟩ := ih (A + u • B i) (by rw [transpose_add,ha,transpose_smul,hb])
    refine ⟨Function.update b i u,?_⟩
    have eq : ∑ j ∈ S, Function.update b i u j • B j = ∑ j ∈ S, b j • B j :=
      Finset.sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Function.update_self,eq,
      add_comm (split (B i) (s i) (t i)),← add_assoc,← add_assoc]
    apply hu.trans
    rw [add_right_comm A (u • B i)] at h
    exact h

variable [Fintype κ]

open scoped Classical in
theorem maxRank (A : Matrix I I F) (ha : Aᵀ = A) (B : κ → Matrix I I F)
    (hb : ∀ i, (B i)ᵀ = B i) (hr : ∀ i, (B i).rank ≤ 3) (hq : 4 ≤ Fintype.card F) :
    (Finset.univ.sup fun b : κ → F => (Even.pencil A B b).rank) =
    (Finset.univ.sup fun v : (κ → F) × (κ → F) =>
      (A + ∑ i, (v.1 i • (B i - piece (B i)) + v.2 i • piece (B i))).rank) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro b _
    refine le_trans ?_ (Finset.le_sup (b := (b,b)) (f := fun v : (κ → F) × (κ → F) =>
      (A + ∑ i, (v.1 i • (B i - piece (B i)) + v.2 i • piece (B i))).rank) (Finset.mem_univ _))
    simp [Even.pencil,smul_sub]
  · apply Finset.sup_le
    intro v _
    obtain ⟨b,h⟩ := mergeAll A ha B hb (fun i => lt_of_le_of_lt (hr i) hq)
      v.1 v.2 Finset.univ
    exact h.trans (Finset.le_sup (f := fun u => (Even.pencil A B u).rank) (Finset.mem_univ b))

end Char2Symplectic.Cubic
