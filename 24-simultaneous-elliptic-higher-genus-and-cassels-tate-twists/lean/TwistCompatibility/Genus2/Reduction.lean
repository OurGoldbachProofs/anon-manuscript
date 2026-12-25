import Mathlib

namespace TwistCompatibility.Genus2
open Module Submodule LinearMap
variable {F U V : Type} [Field F] [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup V] [Module F V]

theorem restrictedRank (f : U →ₗ[F] V) (X : Submodule F U) :
    finrank F (X.map f) + finrank F (X ⊓ ker f : Submodule F U) = finrank F X := by
  have h := (f.domRestrict X).finrank_range_add_finrank_ker
  rw [range_domRestrict, ker_domRestrict, ← finrank_map_subtype_eq, map_comap_subtype] at h
  exact h

omit [FiniteDimensional F U] in
theorem imageMeet {X Y : Submodule F U} {f : U →ₗ[F] V}
    (h : ker f ≤ Y) : (X ⊓ Y).map f = X.map f ⊓ Y.map f := by
  refine le_antisymm (le_inf (map_mono inf_le_left) (map_mono inf_le_right)) ?_
  rintro _ ⟨⟨x,hx,rfl⟩,hy⟩
  have ht : x ∈ comap f (Y.map f) := hy
  rw [comap_map_eq, sup_eq_left.mpr h] at ht
  exact ⟨x,⟨hx,ht⟩,rfl⟩

theorem quotientRank (X K : Submodule F U) :
    finrank F (X.map K.mkQ) + finrank F (X ⊓ K : Submodule F U) = finrank F X := by
  have h := restrictedRank K.mkQ X
  rw [Submodule.ker_mkQ] at h
  exact h

/-- The quotient is realized inside the ambient quotient by K. -/
def reduced (B : LinearMap.BilinForm F U) (Γ K : Submodule F U) :=
  (Γ ⊓ B.orthogonal K).map K.mkQ

theorem reduction (B : LinearMap.BilinForm F U) (Γ K L : Submodule F U)
    (h : K ≤ L) (hl : L ≤ B.orthogonal K) :
    finrank F (Γ ⊓ L : Submodule F U) = finrank F (Γ ⊓ K : Submodule F U) +
      finrank F (reduced B Γ K ⊓ L.map K.mkQ : Submodule F (U ⧸ K)) := by
  unfold reduced
  rw [← imageMeet (show ker K.mkQ ≤ L by simpa using h), inf_assoc, inf_eq_right.mpr hl]
  have m := quotientRank (Γ ⊓ L) K
  rw [inf_assoc, inf_eq_right.mpr h, add_comm] at m
  exact m.symm

theorem dimensionPerp {B : LinearMap.BilinForm F U} (nd : B.Nondegenerate) (X : Submodule F U) :
    finrank F X + finrank F (B.orthogonal X) = finrank F U := by
  have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := B) X
  rwa [nd.ker_eq_bot, inf_bot_eq, finrank_bot, add_zero] at h

omit [FiniteDimensional F U] in
theorem perpSup (B : LinearMap.BilinForm F U) (X Y : Submodule F U) :
    B.orthogonal (X ⊔ Y) = B.orthogonal X ⊓ B.orthogonal Y := by
  ext u
  simp only [mem_inf, LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h
    exact ⟨fun v hv => h v (mem_sup_left hv),fun v hv => h v (mem_sup_right hv)⟩
  rintro ⟨h,g⟩ x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp hx
  rw [map_add, LinearMap.add_apply, h a ha, g b hb, add_zero]

theorem reducedHalf {B : LinearMap.BilinForm F U} (nd : B.Nondegenerate)
    {Γ K : Submodule F U} (hg : B.orthogonal Γ = Γ) (hk : K ≤ B.orthogonal K) :
    2 * finrank F (reduced B Γ K) = finrank F ((B.orthogonal K).map K.mkQ) := by
  have a := dimensionPerp nd Γ
  rw [hg] at a
  have b := dimensionPerp nd (Γ ⊔ K)
  rw [perpSup, hg] at b
  have c := finrank_sup_add_finrank_inf_eq Γ K
  have d := quotientRank (Γ ⊓ B.orthogonal K) K
  rw [inf_assoc, inf_eq_right.mpr hk] at d
  have e := quotientRank (B.orthogonal K) K
  rw [inf_eq_right.mpr hk] at e
  have f := dimensionPerp nd K
  unfold reduced
  omega

omit [FiniteDimensional F U] in
/-- Every lift, including lifts outside Γ, pairs to zero with every other lift. -/
theorem reducedIsotropic {B : LinearMap.BilinForm F U} (refl : B.IsRefl)
    {Γ K : Submodule F U} (hg : B.orthogonal Γ = Γ) (hk : K ≤ B.orthogonal K) :
    comap K.mkQ (reduced B Γ K) ≤ B.orthogonal (comap K.mkQ (reduced B Γ K)) := by
  unfold reduced
  rw [comap_map_eq, Submodule.ker_mkQ]
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp hx
  apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
  intro y hy
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp hy
  have a' : a ∈ B.orthogonal Γ := hg.symm ▸ ha.1
  have ab := LinearMap.BilinForm.mem_orthogonal_iff.mp a' u hu.1
  have av := LinearMap.BilinForm.mem_orthogonal_iff.mp ha.2 v hv
  have bu := refl _ _ (LinearMap.BilinForm.mem_orthogonal_iff.mp hu.2 b hb)
  have bv := LinearMap.BilinForm.mem_orthogonal_iff.mp (hk hb) v hv
  simp only [map_add, LinearMap.add_apply, ab, av, bu, bv, add_zero]

theorem reductionLagrangian {B : LinearMap.BilinForm F U} (nd : B.Nondegenerate) (refl : B.IsRefl)
    {Γ K : Submodule F U} (hg : B.orthogonal Γ = Γ) (hk : K ≤ B.orthogonal K) :
    reduced B Γ K ≤ (B.orthogonal K).map K.mkQ ∧
    comap K.mkQ (reduced B Γ K) ≤ B.orthogonal (comap K.mkQ (reduced B Γ K)) ∧
    2 * finrank F (reduced B Γ K) = finrank F ((B.orthogonal K).map K.mkQ) :=
  ⟨map_mono inf_le_right, reducedIsotropic refl hg hk, reducedHalf nd hg hk⟩

/-- Two disjoint endpoint intersections consume at most the dimension of W. -/
theorem endpointSum (W X Y : Submodule F U) (h : Disjoint X Y) :
    finrank F (W ⊓ X : Submodule F U) + finrank F (W ⊓ Y : Submodule F U) ≤ finrank F W := by
  have t : Disjoint (W ⊓ X) (W ⊓ Y) := h.mono inf_le_right inf_le_right
  rw [← finrank_sup_add_finrank_inf_eq, t.eq_bot, finrank_bot, add_zero]
  exact finrank_mono (sup_le inf_le_left inf_le_left)

theorem restoreOne {B : LinearMap.BilinForm F U} (nd : B.Nondegenerate)
    {Γ K X Y Z : Submodule F U} (hg : B.orthogonal Γ = Γ)
    (hxy : X ⊓ Y = K) (hx : X ≤ B.orthogonal K) (hy : Y ≤ B.orthogonal K)
    (hz : K ≤ Z) {r : ℕ} (hr : finrank F ((B.orthogonal K).map K.mkQ) = 2*r) :
    min (finrank F (Γ ⊓ X : Submodule F U)) (finrank F (Γ ⊓ Y : Submodule F U)) ≤
      finrank F (Γ ⊓ Z : Submodule F U) + r/2 := by
  have kx : K ≤ X := hxy ▸ inf_le_left
  have ky : K ≤ Y := hxy ▸ inf_le_right
  have half := reducedHalf nd hg (kx.trans hx)
  have dis : Disjoint (X.map K.mkQ) (Y.map K.mkQ) := by
    rw [disjoint_iff, ← imageMeet (show ker K.mkQ ≤ Y by simpa using ky), hxy]
    apply bot_unique
    rw [map_le_iff_le_comap]
    change K ≤ ker K.mkQ
    rw [Submodule.ker_mkQ]
  have b := endpointSum (reduced B Γ K) _ _ dis
  have a := finrank_mono (inf_le_inf (le_refl Γ) hz)
  rw [reduction B Γ K X kx hx, reduction B Γ K Y ky hy]
  omega

end TwistCompatibility.Genus2
