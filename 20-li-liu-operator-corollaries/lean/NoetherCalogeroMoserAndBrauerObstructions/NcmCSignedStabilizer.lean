import NoetherCalogeroMoserAndBrauerObstructions.NcmCSquareGalois
import NoetherCalogeroMoserAndBrauerObstructions.NcmCSquareEquivariance

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Signed

noncomputable section

open IntermediateField

variable (k : Type*) [Field k] (n : ℕ)

open Polynomial

theorem rootImage (σ : ratField k n ≃ₐ[k] ratField k n)
    (hσ : σ ∈ (base k n).fixingSubgroup) (i : Fin n) :
    ∃ j, σ (rootVar k n i) ^ 2 = y k n j := by
  let K := base k n
  obtain ⟨p,hp⟩ := liftOrbit k n K le_rfl
  have he (x : ratField k n) : aeval x p = eval x (orbitPoly k n) := by
    rw [← hp, eval_map, aeval_def]
  let f := K.fixingSubgroupEquiv ⟨σ,hσ⟩
  have hx : aeval (rootVar k n i) p = 0 := by
    rw [he, orbitRoot]
    exact ⟨i,rfl⟩
  have h := aeval_algHom_apply f (rootVar k n i) p
  rw [hx,map_zero,he,orbitRoot] at h
  exact h

theorem recognizeAction (σ : ratField k n ≃ₐ[k] ratField k n) :
    σ ∈ (base k n).fixingSubgroup ↔
      ∃ π ε, σ = action k n π ε := by
  constructor
  · intro hσ
    choose f hf using rootImage k n σ hσ
    have hi : Function.Injective f := by
      intro i j hij
      have hh : σ (y k n i) = σ (y k n j) := by rw [y,y,map_pow,map_pow,hf,hf,hij]
      exact (yIndependent k n).injective (σ.injective hh)
    let π := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
    have hε (i : Fin n) : ∃ u : ℤˣ,
        σ (rootVar k n i) = coeffSign (ratField k n) u * rootVar k n (π i) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hf i) with h | h
      · exact ⟨1, by rw [map_one,one_mul]; exact h⟩
      · exact ⟨-1, by rw [coeffSign_negative, neg_one_mul]; exact h⟩
    choose ε hε using hε
    refine ⟨π, ε, ?_⟩
    have he := rootExt k n σ.toAlgHom (action k n π ε).toAlgHom fun i =>
      (hε i).trans (action_apply k n π ε i).symm
    exact AlgEquiv.ext (fun x => AlgHom.congr_fun he x)
  · rintro ⟨π,ε,rfl⟩
    exact action_fixes_base k n π ε

end

end NoetherCalogeroMoserAndBrauerObstructions.Signed
