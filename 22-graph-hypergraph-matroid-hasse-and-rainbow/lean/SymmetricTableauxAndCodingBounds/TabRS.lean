module
public import SymmetricTableauxAndCodingBounds.TabFinite

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section

namespace SymmetricTableauxAndCodingBounds.Tableau

open Finset

variable {n : ℕ} (σ : Equiv.Perm (Fin n))

def rowInsert : StandardPair n :=
  standardize (insert (permMatrix σ))
    (fun j => (content_P _ j).trans (perm_col _ j))
    (fun i => (content_Q _ i).trans (perm_row _ i))

lemma delete_rows (u : StandardPair n) (i : Fin n) : ∑ j, delete (forget u) i j = 1 := by
  rw [← content_Q, insert_delete]
  exact u.2.2.property i

lemma delete_cols (u : StandardPair n) (j : Fin n) : ∑ i, delete (forget u) i j = 1 := by
  rw [← content_P, insert_delete]
  exact u.2.1.property j

def rowDelete (u : StandardPair n) : Equiv.Perm (Fin n) :=
  readPerm (delete (forget u)) (delete_rows u) (delete_cols u)

lemma forget_rowInsert : forget (rowInsert σ) = insert (permMatrix σ) := rfl

lemma perm_rowDelete (u : StandardPair n) : permMatrix (rowDelete u) = delete (forget u) :=
  perm_read _ _ _

theorem delete_rowInsert : rowDelete (rowInsert σ) = σ := by
  apply perm_inj
  rw [perm_rowDelete, forget_rowInsert, delete_insert]

theorem insert_rowDelete (u : StandardPair n) : rowInsert (rowDelete u) = u := by
  apply forget_injective
  rw [forget_rowInsert, perm_rowDelete, insert_delete]

/-- Robinson–Schensted in the horizontal-strip model of standard tableaux. -/
def rs (n : ℕ) : Equiv.Perm (Fin n) ≃ StandardPair n :=
  ⟨rowInsert, rowDelete, delete_rowInsert, insert_rowDelete⟩

def flipPair (u : StandardPair n) : StandardPair n := ⟨u.1, u.2.2, u.2.1⟩

theorem rs_symmetry : rs n σ⁻¹ = flipPair (rs n σ) := by
  apply forget_injective
  change forget (rowInsert σ⁻¹) = exchange (forget (rowInsert σ))
  rw [forget_rowInsert, forget_rowInsert, perm_inv, rsk_transpose]

def P : Σ b : Diagram n, SYT b := ⟨(rs n σ).1,(rs n σ).2.1⟩

def Q : Σ b : Diagram n, SYT b := ⟨(rs n σ).1,(rs n σ).2.2⟩

theorem insertion_inverse : P σ⁻¹ = Q σ := by
  unfold P
  rw [rs_symmetry]
  rfl

theorem is_involution_iff : σ ^ 2 = 1 ↔ (rs n σ).2.1 = (rs n σ).2.2 := by
  rw [pow_two, mul_eq_one_iff_inv_eq, ← (rs n).injective.eq_iff, rs_symmetry]
  generalize rs n σ = u
  obtain ⟨a,p,q⟩ := u
  simp [flipPair, eq_comm]

theorem is_involution_iff_P_eq_Q : σ ^ 2 = 1 ↔ P σ = Q σ := by
  rw [is_involution_iff]
  simp [P,Q]

noncomputable def f {n : ℕ} (b : Diagram n) : ℕ := Fintype.card (SYT b)

theorem sum_squares (n : ℕ) : ∑ b : Diagram n, f b ^ 2 = n.factorial := by
  simpa [StandardPair, Fintype.card_sigma, Fintype.card_prod, Fintype.card_perm,
    f, pow_two] using (Fintype.card_congr (rs n)).symm

def diagonalPair (p : Σ b : Diagram n, SYT b) : StandardPair n :=
  ⟨p.1, p.2, p.2⟩

def readDiagonal (p : Σ b : Diagram n, SYT b) : {τ : Equiv.Perm (Fin n) // τ ^ 2 = 1} :=
  ⟨(rs n).symm (diagonalPair p), by
    rw [is_involution_iff, Equiv.apply_symm_apply]
    rfl⟩

def involutionEquiv (n : ℕ) :
    {τ : Equiv.Perm (Fin n) // τ ^ 2 = 1} ≃ Σ b : Diagram n, SYT b where
  toFun τ := P τ.val
  invFun := readDiagonal
  left_inv τ := by
    apply Subtype.ext
    apply (rs n).injective
    change rs n ((rs n).symm (diagonalPair (P τ.val))) = _
    rw [Equiv.apply_symm_apply]
    have h := (is_involution_iff τ.val).mp τ.property
    unfold diagonalPair P
    generalize rs n τ.val = u at h ⊢
    obtain ⟨b,p,q⟩ := u
    change p = q at h
    subst q
    rfl
  right_inv p := by
    change P ((rs n).symm (diagonalPair p)) = _
    unfold P
    rw [Equiv.apply_symm_apply]
    rfl

theorem involution_count (n : ℕ) :
    ∑ b : Diagram n, f b = Fintype.card {τ : Equiv.Perm (Fin n) // τ ^ 2 = 1} := by
  simpa [Fintype.card_sigma, f] using (Fintype.card_congr (involutionEquiv n)).symm

end SymmetricTableauxAndCodingBounds.Tableau
