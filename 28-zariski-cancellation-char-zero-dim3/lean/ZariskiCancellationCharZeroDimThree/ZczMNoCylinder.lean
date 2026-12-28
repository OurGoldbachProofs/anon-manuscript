import ZariskiCancellationCharZeroDimThree.ZczMRetract

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Compression

noncomputable section

variable {k σ : Type} [Field k] [Infinite k]

/-- Freezing the active parameter at zero loses polynomiality even after taking the cylinder. -/
theorem drop_zero (v : k) :
    ¬ Nonempty (Tube v 0 ≃ₐ[k] MvPolynomial σ k) := by
  rintro ⟨e⟩
  apply split_forbidden e (AlgHom.id k _) (fun _ _ => rfl) 0 (-1)
    (by ring) (by ring) (by simp)
  refine ⟨Y v 0, ?_⟩
  simp only [AlgHom.id_apply, map_zero,map_neg,map_one,det, mul_zero,add_zero,sub_zero,
    sub_neg_eq_add]

/-- A split, reduced fibre at p = 1 obstructs every chart retaining p. -/
theorem drop_preserving (v d r : k) (hr : r*(r+1)+d = 0) (hne : r ≠ -1-r)
    (e : Tube v d ≃ₐ[k] MvPolynomial σ k) (i : σ) : e (P v d) ≠ MvPolynomial.X i := by
  intro h
  obtain ⟨ρ,hp,he⟩ := retract_one e (P v d) i h
  have hs : (-1-r)*(-1-r+1)+d = 0 := by
    rw [show (-1-r)*(-1-r+1) = r*(r+1) by ring]
    exact hr
  apply split_forbidden e ρ he r (-1-r) hr hs hne
  rw [map_sub,map_neg,map_one]
  apply quad_factor _ (ρ (Y v d)) _ _ (algebraMap k (Tube v d) d)
  · have hxy := congrArg ρ (det v d)
    simpa only [map_add,map_mul,map_one,map_pow,AlgHom.commutes,hp,one_pow,one_mul] using hxy
  · simpa using congrArg (algebraMap k (Tube v d)) hr

end

end ZariskiCancellationCharZeroDimThree.Compression
