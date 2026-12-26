module

public import GRHSynthesis.RealField

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesis.RQ
noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units Real
open scoped Classical

variable (K : Type*) [Field K] [NumberField K] [IsTotallyReal K]

theorem torsion_two (h : Module.finrank ℚ K = 2) : torsionOrder K = 2 := by
  have h2 := Nat.le_of_dvd (torsionOrder_pos K) (even_torsionOrder K).two_dvd
  by_contra he
  obtain ⟨μ, hμ⟩ : ∃ μ : torsion K, orderOf μ = torsionOrder K :=
    IsCyclic.exists_ofOrder_eq_natCard
  rw [← IsPrimitiveRoot.iff_orderOf, ← IsPrimitiveRoot.coe_submonoidClass_iff,
    ← IsPrimitiveRoot.coe_units_iff] at hμ
  have hm := hμ.map_of_injective (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  have ht := IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt (by omega : 2 < torsionOrder K) hm
  rw [IsTotallyReal.finrank] at h
  omega

/-- The one-column regulator matrix measures a generator of the free
part of the unit group, up to inversion. -/
theorem fundamental_unit (h : Module.finrank ℚ K = 2) :
    ∃ (w : InfinitePlace K) (i : Fin (rank K)) (u : (𝓞 K)ˣ),
      (u = fundSystem K i ∨ u = (fundSystem K i)⁻¹) ∧
      1 < w (u : K) ∧ regulator K = log (w (u : K)) := by
  have hr : rank K = 1 := by
    rw [rank, card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyReal.nrComplexPlaces_eq_zero,
      ← IsTotallyReal.finrank, h]
  let e := equivFinRank K
  let T := {w : InfinitePlace K // w ≠ dirichletUnitTheorem.w₀}
  have ht : Fintype.card T = 1 := by rw [← Fintype.card_congr e, Fintype.card_fin, hr]
  obtain ⟨v,hv⟩ := Fintype.card_eq_one_iff.mp ht
  let : Unique T := ⟨⟨v⟩,hv⟩
  have he := regulator_eq_det K _ e.symm
  rw [Matrix.det_unique, Matrix.of_apply, IsTotallyReal.mult_eq, Nat.cast_one, one_mul] at he
  let u := fundSystem K (e.symm v)
  change regulator K = |log (v.val (u : K))| at he
  have hp : 0 < v.val (u : K) := InfinitePlace.pos_iff.mpr (by simp)
  have hu : 0 < |log (v.val (u : K))| := he ▸ regulator_pos K
  rcases lt_or_gt_of_ne (abs_pos.mp hu) with hl | hl
  · refine ⟨v.val, e.symm v, u⁻¹, Or.inr rfl, ?_, ?_⟩
    · simpa using (one_lt_inv₀ hp).mpr ((log_neg_iff hp).mp hl)
    · rw [he, abs_of_neg hl]
      simp
  · exact ⟨v.val, e.symm v, u, Or.inl rfl, (log_pos_iff hp.le).mp hl,
      he.trans (abs_of_pos hl)⟩

end
end GRHSynthesis.RQ
