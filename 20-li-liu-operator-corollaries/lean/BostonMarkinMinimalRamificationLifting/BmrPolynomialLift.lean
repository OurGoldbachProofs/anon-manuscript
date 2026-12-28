import BostonMarkinMinimalRamificationLifting.BmrFieldGrid

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

open MvPolynomial

variable {σ F K : Type} [Finite σ] [Field F] [Fintype F] [Field K]

theorem perturb_descend (P : MvPolynomial σ F) (e : F →+* K) (t : σ → K)
    (ht : eval₂ e t P ≠ 0) (hd : ∀ i, P.degreeOf i < Fintype.card F) :
    ∃ a : σ → F, eval a P ≠ 0 := by
  have hp : P ≠ 0 := fun h => ht (by rw [h, eval₂_zero])
  obtain ⟨v,_,hv⟩ := rectangular_descent P (fun _ => Finset.univ) hp (by simpa using hd)
  exact ⟨v,hv⟩

theorem joint_descent {J : Type} [Fintype J] (P : J → MvPolynomial σ F)
    (e : F →+* K) (t : σ → K) (ht : ∀ j, eval₂ e t (P j) ≠ 0)
    (hd : ∀ i, (∑ j, (P j).degreeOf i) < Fintype.card F) :
    ∃ a : σ → F, ∀ j, eval a (P j) ≠ 0 := by
  have hn : eval₂ e t (∏ j, P j) ≠ 0 := by
    change (eval₂Hom e t) _ ≠ 0
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => ht j
  obtain ⟨a,ha⟩ := perturb_descend _ e t hn
    (fun i => (degreeOf_prod_le i Finset.univ P).trans_lt (hd i))
  rw [map_prod] at ha
  exact ⟨a,fun j => Finset.prod_ne_zero_iff.mp ha j (Finset.mem_univ _)⟩

end BostonMarkinMinimalRamificationLifting

end
