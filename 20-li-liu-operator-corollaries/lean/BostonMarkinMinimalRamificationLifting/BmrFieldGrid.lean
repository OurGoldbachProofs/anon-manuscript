import BostonMarkinMinimalRamificationLifting.BmrGrid

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

open MvPolynomial

variable {σ K F : Type} [Finite σ] [Field K] [Field F] [Fintype F]

theorem subfield_grid (e : F →+* K) (P : MvPolynomial σ K) (hp : P ≠ 0)
    (h : ∀ i, P.degreeOf i < Fintype.card F) :
    ∃ a : σ → F, eval (e ∘ a) P ≠ 0 := by
  classical
  let S := Finset.univ.image e
  have hs : S.card = Fintype.card F :=
    (Finset.card_image_of_injective _ e.injective).trans Finset.card_univ
  obtain ⟨v,hv,hn⟩ := rectangular_descent P (fun _ => S) hp (by simpa only [hs] using h)
  have w (i : σ) : ∃ x : F, e x = v i := by
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp (hv i)
    exact ⟨x,hx⟩
  refine ⟨fun i => (w i).choose, ?_⟩
  have hw : (e ∘ fun i => (w i).choose) = v := funext fun i => (w i).choose_spec
  rwa [hw]

theorem subfield_detection (e : F →+* K) (P : MvPolynomial σ K)
    (h : ∀ i, P.degreeOf i < Fintype.card F) :
    (∀ a : σ → F, eval (e ∘ a) P = 0) ↔ P = 0 := by
  constructor
  · intro hz
    by_contra hn
    obtain ⟨a,ha⟩ := subfield_grid e P hn h
    exact ha (hz a)
  · rintro rfl a
    exact map_zero _

end BostonMarkinMinimalRamificationLifting

end
