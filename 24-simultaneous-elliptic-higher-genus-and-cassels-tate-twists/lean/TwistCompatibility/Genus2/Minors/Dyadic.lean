import TwistCompatibility.Genus2.Reduction

noncomputable section
namespace TwistCompatibility.Genus2.Dyadic
open Module Submodule LinearMap
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

abbrev Triple (V : Type) := V × V × V

def a : Triple V →ₗ[F] V := LinearMap.fst _ _ _
def b : Triple V →ₗ[F] V := (LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _)
def c : Triple V →ₗ[F] V := (LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _)
def unit : V →ₗ[F] Triple V := (LinearMap.inr _ _ _).comp (LinearMap.inl _ _ _)
def ac : Triple V →ₗ[F] V × V := a.prod c

/-- The dyadic form in the basis (-1,5,2). -/
def pairing (B : LinearMap.BilinForm F V) : LinearMap.BilinForm F (Triple V) :=
  B.comp a a + B.comp b c + B.comp c b

theorem pairing_apply (B : LinearMap.BilinForm F V) (x y : Triple V) :
    pairing B x y = B x.1 y.1 + B x.2.1 y.2.2 + B x.2.2 y.2.1 := rfl

def K5 (L : Submodule F (Triple V)) := L.comap unit
def C (L : Submodule F (Triple V)) := L.map c
def A (L : Submodule F (Triple V)) := (L ⊓ ker c).map a

theorem pure_unit (B : LinearMap.BilinForm F V)
    (L : Submodule F (Triple V)) (hl : (pairing B).orthogonal L = L) :
    K5 L = B.orthogonal (C L) := by
  ext y
  rw [K5, mem_comap, LinearMap.BilinForm.mem_orthogonal_iff]
  have h (x : Triple V) : pairing B x (unit (F := F) y) = B (c (F := F) x) y := by
    change B x.1 0 + B x.2.1 0 + B x.2.2 y = B x.2.2 y
    simp
  constructor
  · intro hy z hz
    obtain ⟨x,hx,rfl⟩ := hz
    rw [← h]
    exact LinearMap.BilinForm.mem_orthogonal_iff.mp (hl.symm ▸ hy) x hx
  · intro hy
    rw [← hl]
    exact LinearMap.BilinForm.mem_orthogonal_iff.mpr fun x hx =>
      (h x).trans (hy (c (F := F) x) ⟨x,hx,rfl⟩)

theorem negative_isotropic (B : LinearMap.BilinForm F V)
    (L : Submodule F (Triple V)) (hl : (pairing B).orthogonal L = L) :
    A L ≤ B.orthogonal (A L) := by
  rintro _ ⟨x,⟨hx,hcx⟩,rfl⟩
  apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
  rintro _ ⟨y,⟨hy,hcy⟩,rfl⟩
  have h := LinearMap.BilinForm.mem_orthogonal_iff.mp
    (show x ∈ (pairing B).orthogonal L from hl.symm ▸ hx) y hy
  change x.2.2 = 0 at hcx
  change y.2.2 = 0 at hcy
  rw [pairing_apply, hcx,hcy,map_zero,map_zero, LinearMap.zero_apply,add_zero,add_zero] at h
  exact h

theorem range_unit : LinearMap.range (unit : V →ₗ[F] Triple V) = ker ac := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    rfl
  · intro hx
    change (x.1, x.2.2) = ((0,0) : V × V) at hx
    exact ⟨x.2.1, Prod.ext (Prod.mk.inj hx.symm).1 (Prod.ext rfl (Prod.mk.inj hx.symm).2)⟩

theorem sameAC (L : Submodule F (Triple V)) {x y : V} (u v : V)
    (hu : (x,u,y) ∈ L) (hv : (x,v,y) ∈ L) : u - v ∈ K5 L := by
  change ((0,u-v,0) : Triple V) ∈ L
  simpa using L.sub_mem hu hv

/-- Equality of the two lifted b-coordinates is required only modulo the
sum of the two pure-unit kernels. -/
theorem compatible (L M : Submodule F (Triple V)) (x y : V) :
    (x,y) ∈ (L ⊓ M).map ac ↔ ∃ u v, (x,u,y) ∈ L ∧ (x,v,y) ∈ M ∧ u - v ∈ K5 L ⊔ K5 M := by
  constructor
  · rintro ⟨⟨w,u,z⟩,⟨hl,hm⟩,h⟩
    change (w,z) = (x,y) at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨u,u,hl,hm,by simp⟩
  · rintro ⟨u,v,hu,hv,h⟩
    obtain ⟨s,hs,t,ht,e⟩ := mem_sup.mp h
    change ((0,s,0) : Triple V) ∈ L at hs
    change ((0,t,0) : Triple V) ∈ M at ht
    refine ⟨(x,u-s,y),⟨?_,?_⟩,rfl⟩
    · simpa using L.sub_mem hu hs
    · rw [show u-s = v+t by rw [← eq_sub_iff_add_eq.mp e]; abel]
      simpa using M.add_mem hv ht

variable [FiniteDimensional F V]

theorem unit_dimension (L : Submodule F (Triple V)) :
    finrank F (K5 L) = finrank F (L ⊓ ker ac : Submodule F (Triple V)) := by
  have hi : Function.Injective (unit : V →ₗ[F] Triple V) :=
    fun _ _ h => congrArg (fun x => x.2.1) h
  have hr := restrictedRank unit (K5 L)
  rw [LinearMap.ker_eq_bot.mpr hi, inf_bot_eq, finrank_bot, add_zero, K5,
    map_comap_eq, range_unit, inf_comm] at hr
  exact hr.symm

theorem decomposition (B : LinearMap.BilinForm F V)
    (nd : B.Nondegenerate) (refl : B.IsRefl) (L : Submodule F (Triple V))
    (hl : (pairing B).orthogonal L = L) {g : ℕ}
    (hv : finrank F V = 2*g) (hL : finrank F L = 3*g) :
    C L = B.orthogonal (K5 L) ∧ A L = B.orthogonal (A L) ∧ finrank F (A L) = g := by
  have hc : C L = B.orthogonal (K5 L) := by
    rw [pure_unit B L hl, LinearMap.BilinForm.orthogonal_orthogonal nd refl]
  have h₀ := dimensionPerp nd (K5 L)
  rw [← hc] at h₀
  have h₁ := restrictedRank c L
  have h₂ := restrictedRank a (L ⊓ ker c)
  rw [inf_assoc, inf_comm (ker c), ← ker_prod, ← ac, ← unit_dimension] at h₂
  have h₃ := dimensionPerp nd (A L)
  rw [← C] at h₁
  rw [← A] at h₂
  refine ⟨hc, Submodule.eq_of_le_of_finrank_eq (negative_isotropic B L hl) ?_, ?_⟩ <;>
    omega

theorem intersection_dimension (L M : Submodule F (Triple V)) :
    finrank F (L ⊓ M : Submodule F (Triple V)) =
      finrank F ((L ⊓ M).map ac) + finrank F (K5 L ⊓ K5 M : Submodule F V) := by
  rw [← restrictedRank ac, ← unit_dimension, K5, comap_inf]
  rfl

end TwistCompatibility.Genus2.Dyadic
