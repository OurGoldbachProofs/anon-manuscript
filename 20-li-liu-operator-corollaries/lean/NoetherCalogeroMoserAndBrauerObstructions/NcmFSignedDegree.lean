import NoetherCalogeroMoserAndBrauerObstructions.NcmCSquares
import NoetherCalogeroMoserAndBrauerObstructions.NcmFCoordinates

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section

open IntermediateField Signed

variable (k : Type*) [Field k] (n : ℕ)

theorem integral_over_signed_base (K : IntermediateField k (ratField k n))
    (hK : base k n ≤ K) (x : ratField k n) :
    IsIntegral K (substitute k n x) := by
  let f := (substitute k n).toRingHom
  let g := (f.comp (algebraMap (symField k n) (ratField k n))).codRestrict K
    (fun y => hK ((map_mem_map _ _).mpr y.prop))
  have hpos : 0 < Module.finrank (symField k n) (ratField k n) := by
    rw [symField_degree]
    exact Nat.card_pos
  let := FiniteDimensional.of_finrank_pos hpos
  exact IsIntegral.map_of_comp_eq g f rfl (IsIntegral.of_finite (symField k n) x)

theorem algebraic_over_signed_base (K : IntermediateField k (ratField k n))
    (hK : base k n ≤ K) : Algebra.IsAlgebraic K (ratField k n) := by
  have ht : adjoin K (Set.range (rootVar k n)) = ⊤ :=
    adjoin_eq_top_of_adjoin_eq_top k (Cyclic.coordinateGenerate k n)
  have hg : ∀ x ∈ Set.range (rootVar k n), IsIntegral K x := by
    rintro _ ⟨i, rfl⟩
    have h := integral_over_signed_base k n K hK (rootVar k n i)
    rw [substitute_root, y] at h
    exact IsIntegral.of_pow (by decide : 0 < 2) h
  have hi := isAlgebraic_adjoin hg
  rw [ht] at hi
  refine ⟨fun x => ?_⟩
  have hx := hi.isAlgebraic (⟨x, mem_top⟩ : (⊤ : IntermediateField K (ratField k n)))
  exact hx.algHom topEquiv.toAlgHom

theorem signed_basis (K : IntermediateField k (ratField k n)) (hK : base k n ≤ K)
    (z : Fin n → ratField k n) (hz : K = adjoin k (Set.range z)) :
    IsTranscendenceBasis k z := by
  have h := algebraic_over_signed_base k n K hK
  rw [hz] at h
  let : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range z)) (ratField k n) :=
    isAlgebraic_adjoin_iff_top.mp h
  exact Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k z
    (elemVar_independent k n).lift_cardinalMk_le_trdeg

def signedEquiv (K : IntermediateField k (ratField k n)) (hK : base k n ≤ K)
    (z : Fin n → ratField k n) (hz : K = adjoin k (Set.range z)) :
    K ≃ₐ[k] ratField k n :=
  (equivOfEq hz).trans (signed_basis k n K hK z hz).1.aevalEquivField.symm

end

end NoetherCalogeroMoserAndBrauerObstructions
