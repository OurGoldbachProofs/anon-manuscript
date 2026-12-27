import SerreUniformitySiegelAndNonSplitCartan.SusCNormalizer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Cartan

open Matrix
variable {k : Type*} [Field k] {u : k}

/-- The index-two cut survives pullback along an arbitrary representation. -/
theorem index_two_pullback {G H : Type*} [Group G] [Group H] (f : H →* G)
    (K : Subgroup G) (j : G) (hc : ∀ x, f x ∈ K ∨ f x * j⁻¹ ∈ K) :
    (K.comap f).index ≤ 2 := by
  by_cases h : ∀ x, f x ∈ K
  · have ee : K.comap f = ⊤ := top_unique (fun x _ => h x)
    simp [ee]
  push Not at h
  obtain ⟨a,ha⟩ := h
  have hs : Function.Surjective (fun b : Bool =>
      (QuotientGroup.mk (if b then a⁻¹ else 1) : H ⧸ K.comap f)) := by
    intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
    rcases hc x⁻¹ with hx|hx
    · refine ⟨false,QuotientGroup.eq.mpr ?_⟩
      simpa using (K.comap f).inv_mem (show x⁻¹ ∈ K.comap f from hx)
    · refine ⟨true,QuotientGroup.eq.mpr ?_⟩
      have e := K.mul_mem ((hc a).resolve_left ha) (K.inv_mem hx)
      change f ((if true then a⁻¹ else 1)⁻¹ * x) ∈ K
      simpa [mul_assoc] using e
  simpa [Subgroup.index] using Nat.card_le_card_of_surjective _ hs

theorem quadratic_restriction {H : Type*} [Group H] [Fact (¬ IsSquare u)]
    (f : H →* GL (Fin 2) k)
    (hf : ∀ x, f x ∈ Subgroup.normalizer (torus u : Set (GL (Fin 2) k))) :
    ((torus u).comap f).index ≤ 2 ∧
      ∀ x ∈ (torus u).comap f, ∀ z, f x * embed u z = embed u z * f x := by
  exact ⟨index_two_pullback f _ (mirror k) (fun x => normalizer_cosets _ (hf x)),
    fun _ hx z => torus_commute hx ⟨z,rfl⟩⟩

end SerreUniformitySiegelAndNonSplitCartan.Cartan
