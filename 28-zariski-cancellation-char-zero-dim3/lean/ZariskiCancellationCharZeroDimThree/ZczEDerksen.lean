import ZariskiCancellationCharZeroDimThree.ZczETranslation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree

universe u v
variable {k : Type u} [CommRing k] {σ : Type v}

theorem DK_exp_variable [Nontrivial k] [Nontrivial σ] (i : σ) :
    MvPolynomial.X i ∈ DK_exp k (MvPolynomial σ k) := by
  classical
  obtain ⟨j, hj⟩ := exists_ne i
  exact expFixed_le_DK (expTranslate_isExpMap k j) (expTranslate_nonconstant j)
    (expTranslate_fixes hj.symm)

theorem DK_exp_polynomial (k : Type u) [CommRing k] [Nontrivial k]
    (σ : Type v) [Nontrivial σ] : DK_exp k (MvPolynomial σ k) = ⊤ := by
  apply top_unique
  intro p hp
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a => exact (DK_exp k _).algebraMap_mem a
  | add _ _ hp hq => exact (DK_exp k _).add_mem hp hq
  | mul_X _ i hp => exact (DK_exp k _).mul_mem hp (DK_exp_variable i)

theorem DK_exp_affine_space (k : Type u) [CommRing k] [Nontrivial k] (n : ℕ) :
    DK_exp k (MvPolynomial (Fin (n + 2)) k) = ⊤ :=
  DK_exp_polynomial k _

end ZariskiCancellationCharZeroDimThree
