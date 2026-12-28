import LabuteMildnessAndTameGaloisSystems.LmtDegreeBox

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {σ F K : Type} [Finite σ] [Field F] [Fintype F] [Field K]

theorem descend_minor (P : MvPolynomial σ F) (e : F →+* K) (t : σ → K)
    (ht : MvPolynomial.eval₂ e t P ≠ 0) (hd : ∀ i, P.degreeOf i < Fintype.card F) :
    ∃ a : σ → F, MvPolynomial.eval a P ≠ 0 := by
  have hp : P ≠ 0 := fun h => ht (by rw [h, MvPolynomial.eval₂_zero])
  obtain ⟨v,_,hv⟩ := box_witness P (fun _ => Finset.univ) hp (by simpa using hd)
  exact ⟨v,hv⟩

theorem common_point {J : Type} [Fintype J] (P : J → MvPolynomial σ F)
    (e : F →+* K) (t : σ → K) (ht : ∀ j, MvPolynomial.eval₂ e t (P j) ≠ 0)
    (hd : ∀ i, (∑ j, (P j).degreeOf i) < Fintype.card F) :
    ∃ a : σ → F, ∀ j, MvPolynomial.eval a (P j) ≠ 0 := by
  have hn : MvPolynomial.eval₂ e t (∏ j, P j) ≠ 0 := by
    change (MvPolynomial.eval₂Hom e t) _ ≠ 0
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => ht j
  obtain ⟨a,ha⟩ := descend_minor _ e t hn
    (fun i => (MvPolynomial.degreeOf_prod_le i Finset.univ P).trans_lt (hd i))
  rw [map_prod] at ha
  exact ⟨a,fun j => Finset.prod_ne_zero_iff.mp ha j (Finset.mem_univ _)⟩

end LabuteMildnessAndTameGaloisSystems

end
