import ListEdgeColoringPfaffianAndBurnsideSystems.LecPathCover
import ListEdgeColoringPfaffianAndBurnsideSystems.LecSignBlocks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Path


variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

theorem sign_option (σ : Equiv.Perm I) :
    Equiv.Perm.sign (Equiv.optionCongr σ) = Equiv.Perm.sign σ := by
  let π : Equiv.Perm (I ⊕ Unit) := Equiv.Perm.sumCongr σ 1
  have h : Equiv.Perm.sign (Equiv.optionCongr σ) = Equiv.Perm.sign π := by
    apply Equiv.Perm.sign_eq_sign_of_equiv _ _ (Equiv.optionEquivSumPUnit I)
    rintro (_ | i) <;> rfl
  rw [h]
  unfold π
  rw [Equiv.Perm.sign_sumCongr, map_one, mul_one]

def blockSwap (σ : Equiv.Perm I) : Equiv.Perm (Option (I × Bool)) :=
  Equiv.optionCongr (Equiv.prodCongr σ (Equiv.refl Bool))

theorem sign_blockSwap (σ : Equiv.Perm I) :
    Equiv.Perm.sign (blockSwap σ) = 1 := by
  rw [blockSwap, sign_option, Lec.Sign.pairs_sign]

omit [Fintype I] [DecidableEq I] in
theorem col_swap (x : I → ZMod p) (σ : Equiv.Perm I) :
    Delta.col 1 (x ∘ σ) = Delta.col 1 x ∘ blockSwap σ := by
  funext u
  rcases u with _ | ⟨i,b⟩
  · rfl
  cases b <;> rfl

variable (e : Option (I × Bool) ≃ Fin p)

def term (x : I → ZMod p) : ZMod p := (Matrix.vandermonde (Delta.col 1 x ∘ e.symm)).det

theorem term_swap (x : I → ZMod p) (σ : Equiv.Perm I) :
    term e (x ∘ σ) = term e x := by
  let τ := e.permCongr (blockSwap σ)
  have hsign : Equiv.Perm.sign τ = 1 := by
    rw [show τ = e.permCongr (blockSwap σ) by rfl, Equiv.Perm.sign_permCongr, sign_blockSwap]
  have h : Delta.col 1 (x ∘ σ) ∘ e.symm = (Delta.col 1 x ∘ e.symm) ∘ τ := by
    rw [col_swap]
    funext i
    simp [τ, Equiv.permCongr_apply]
  unfold term
  rw [h]
  change ((Matrix.vandermonde (Delta.col 1 x ∘ e.symm)).submatrix τ id).det = _
  rw [Matrix.det_permute, hsign]
  simp

omit [Fintype I] [DecidableEq I] in
theorem term_valid (x : I → ZMod p) : term e x ≠ 0 ↔ Valid x := by
  rw [term, Matrix.det_vandermonde_ne_zero_iff]
  constructor
  · intro h a b he
    apply e.injective
    apply h
    simp [he]
  exact fun h => Function.Injective.comp h e.symm.injective

end Lec.Path

