import NoetherCalogeroMoserAndBrauerObstructions.NcmCSquares

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Signed

noncomputable section

open IntermediateField

variable (k : Type*) [Field k] (n : ℕ)

open Polynomial

def squarePoly : (ratField k n)[X] :=
  ∏ i, (X - C (y k n i))

theorem squarePolyCoeff (d : ℕ) : (squarePoly k n).coeff d ∈ base k n := by
  let p : (ratField k n)[X] := ∏ i, (X - C (rootVar k n i))
  have h (σ : Equiv.Perm (Fin n)) :
      Polynomial.map (permAction k n σ).toRingEquiv.toRingHom p = p := by
    simp only [p, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
    exact Fintype.prod_equiv σ _ _ fun i => congrArg (fun t => X - C t)
      (permAction_rootVar k n σ i)
  have hs : p.coeff d ∈ symField k n := by
    rw [mem_symField]
    intro σ
    exact (Polynomial.coeff_map (p := p) (permAction k n σ).toRingEquiv.toRingHom d).symm.trans (congrArg (fun q : (ratField k n)[X] => q.coeff d) (h σ))
  have he : Polynomial.map (substitute k n).toRingHom p = squarePoly k n := by
    simp only [p, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, squarePoly]
    exact Finset.prod_congr rfl fun i _ => congrArg (fun t => X - C t)
      (substitute_root k n i)
  refine (mem_map _).mpr ⟨_,hs,?_⟩
  exact (Polynomial.coeff_map (p := p) (substitute k n).toRingHom d).symm.trans (congrArg (fun q : (ratField k n)[X] => q.coeff d) he)

theorem liftSquarePoly (K : IntermediateField k (ratField k n)) (hK : base k n ≤ K) :
    ∃ p : K[X], Polynomial.map (algebraMap K (ratField k n)) p = squarePoly k n := by
  have hl : squarePoly k n ∈ lifts (algebraMap K (ratField k n)) :=
    (lifts_iff_coeff_lifts _).mpr fun d =>
      ⟨⟨_,hK (squarePolyCoeff k n d)⟩, rfl⟩
  exact hl

end

end NoetherCalogeroMoserAndBrauerObstructions.Signed
