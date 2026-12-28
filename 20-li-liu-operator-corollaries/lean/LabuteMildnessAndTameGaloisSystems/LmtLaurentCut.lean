import LabuteMildnessAndTameGaloisSystems.LmtLaurentMinor
import LabuteMildnessAndTameGaloisSystems.LmtSharpColumn

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A B F : Type} [Field F]

variable {I σ K : Type} [Fintype I] [DecidableEq I] [Finite σ] [Field K] [Fintype F]

theorem specialize_cut (L : CrossData A B F) (u v : (σ → F) → A → F)
    (M : Matrix I I (MvPolynomial σ F)) (e : F →+* LaurentSeries K)
    (t : σ → LaurentSeries K)
    (ht : ((MvPolynomial.eval₂Hom e t).mapMatrix M).det ≠ 0)
    (cost : σ → I → ℕ) (hc : ∀ x i j, (M i j).degreeOf x ≤ cost x j)
    (hd : ∀ x, (∑ j, cost x j) < Fintype.card F)
    (witness : ∀ a, ((MvPolynomial.eval a).mapMatrix M).det ≠ 0 →
        Rigid (attachColumn L (u a) (v a))) :
    ∃ a, Rigid (attachColumn L (u a) (v a)) := by
  obtain ⟨a,h⟩ := specialize_matrix M e t ht
    (fun x => (column_cost M x _ (hc x)).trans_lt (hd x))
  exact ⟨a,witness a h⟩

end LabuteMildnessAndTameGaloisSystems

end
