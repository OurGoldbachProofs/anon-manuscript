import TwistCompatibility.Genus2.Minors.TwoPlaceLifts

noncomputable section
namespace TwistCompatibility.Genus2.Dyadic
open Module Submodule LinearMap

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

theorem pairing_nondegenerate {B : LinearMap.BilinForm F V} (nd : B.Nondegenerate) :
    (pairing B).Nondegenerate := by
  constructor
  · intro x hx
    refine Prod.ext (nd.1 _ fun v => ?_) (Prod.ext (nd.1 _ fun v => ?_) (nd.1 _ fun v => ?_))
    · simpa [pairing_apply] using hx (v,0,0)
    · simpa [pairing_apply] using hx (0,0,v)
    · simpa [pairing_apply] using hx (0,v,0)
  · intro x hx
    refine Prod.ext (nd.2 _ fun v => ?_) (Prod.ext (nd.2 _ fun v => ?_) (nd.2 _ fun v => ?_))
    · simpa [pairing_apply] using hx (v,0,0)
    · simpa [pairing_apply] using hx (0,0,v)
    · simpa [pairing_apply] using hx (0,v,0)

namespace Factors

theorem first_lift (L : Submodule F (Triple V)) :
    ∃ α : C L →ₗ[F] V ⧸ A L, ∀ p : V × V, p ∈ admissible α ↔ ∃ u, (p.1,u,p.2) ∈ L := by
  obtain ⟨α,hα⟩ := quotient_lift (C L) (A L) (fun y x => ∃ u, (x,u,y) ∈ L)
    (by
      intro y
      constructor
      · rintro ⟨⟨x,u,v⟩,hz,rfl⟩
        exact ⟨x,u,hz⟩
      · rintro ⟨x,u,hz⟩
        exact ⟨(x,u,y),hz,rfl⟩)
    (by
      intro x
      constructor
      · rintro ⟨⟨w,u,y⟩,⟨hz,hy⟩,rfl⟩
        change y = 0 at hy
        subst y
        exact ⟨u,hz⟩
      · rintro ⟨u,hz⟩
        exact ⟨(x,u,0),⟨hz,rfl⟩,rfl⟩)
    (by
      rintro _ _ _ _ ⟨u,hu⟩ ⟨v,hv⟩
      exact ⟨u+v,L.add_mem hu hv⟩)
    (by
      rintro r _ _ ⟨u,hu⟩
      exact ⟨r • u,L.smul_mem r hu⟩)
  exact ⟨α, fun p => (hα p.2 p.1).symm⟩

theorem space_surjective : Function.Surjective (space (F := F) (V := V)) := by
  intro L
  obtain ⟨α,hα⟩ := first_lift L
  obtain ⟨β,hβ⟩ := quotient_lift (admissible α) (K5 L) (fun p u => (p.1,u,p.2) ∈ L)
    hα (fun _ => Iff.rfl) (fun h h' => L.add_mem h h') (fun r {_ _} h => L.smul_mem r h)
  refine ⟨⟨K5 L,C L,A L,α,β⟩,?_⟩
  exact Submodule.ext fun z => (hβ (z.1,z.2.2) z.2.1).symm

theorem lift_unique {D N : Submodule F V} (α α' : D →ₗ[F] V ⧸ N)
    (h : admissible α = admissible α') : α = α' := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨x,hx⟩ := N.mkQ_surjective (α y)
  have hm : (x,y.val) ∈ admissible α := ⟨y.property,hx⟩
  rw [h] at hm
  obtain ⟨_,e⟩ := (admissible_iff α' x y.val).mp hm
  exact hx.symm.trans e

theorem space_injective : Function.Injective (space (F := F) (V := V)) := by
  intro P Q h
  have hk := P.units_eq.symm.trans ((congrArg K5 h).trans Q.units_eq)
  have hc := P.valuation_eq.symm.trans ((congrArg C h).trans Q.valuation_eq)
  have ha := P.negative_eq.symm.trans ((congrArg A h).trans Q.negative_eq)
  have hd : admissible P.a₀ = admissible Q.a₀ := by rw [P.admissible_eq,Q.admissible_eq,h]
  rcases P with ⟨K,D,N,α,β⟩
  rcases Q with ⟨K',D',N',α',β'⟩
  change K = K' at hk
  change D = D' at hc
  change N = N' at ha
  subst K' D' N'
  have ef := lift_unique α α' hd
  subst α'
  have eg : β = β' := by
    refine LinearMap.ext fun z => ?_
    obtain ⟨u,hu⟩ := K.mkQ_surjective (β z)
    have hm : (z.val.1,u,z.val.2) ∈ (Factors.mk K D N α β).space := ⟨z.property,hu⟩
    rw [h] at hm
    obtain ⟨_,e⟩ := (space_iff _ _ _ _).mp hm
    exact hu.symm.trans e
  subst β'
  rfl

/-- The two successive quotient equations parametrize all subspaces uniquely. -/
def subspaceEquiv : Factors F V ≃ Submodule F (Triple V) :=
  Equiv.ofBijective space ⟨space_injective,space_surjective⟩

/-- The extra condition on the two quotient maps is the vanishing of the pairing
on compatible lifts. Its role is separate from the dimension calculation. -/
def Valid (B : LinearMap.BilinForm F V) (P : Factors F V) : Prop :=
  P.valuation = B.orthogonal P.units ∧ P.negative = B.orthogonal P.negative ∧
    ∀ x u y x' u' y', (x,u,y) ∈ P.space → (x',u',y') ∈ P.space →
      B x x' + B u y' + B y u' = 0

variable [FiniteDimensional F V]

theorem dimension (P : Factors F V) :
    finrank F P.space = finrank F P.valuation + finrank F P.negative + finrank F P.units := by
  have h₁ := restrictedRank c P.space
  have h₂ := restrictedRank a (P.space ⊓ ker c)
  rw [inf_assoc,inf_comm (ker c),← ker_prod,← ac,← unit_dimension] at h₂
  rw [← P.valuation_eq,← P.negative_eq,← P.units_eq]
  unfold C A
  omega

variable {B : LinearMap.BilinForm F V} {g : ℕ}

theorem valid_dimension (nd : B.Nondegenerate) (hv : finrank F V = 2*g)
    {P : Factors F V} (hp : Valid B P) : finrank F P.space = 3*g := by
  have h₁ := dimensionPerp nd P.units
  have h₂ := dimensionPerp nd P.negative
  rw [← hp.1] at h₁
  rw [← hp.2.1] at h₂
  rw [P.dimension]
  omega

theorem valid_iff (nd : B.Nondegenerate) (refl : B.IsRefl) (hv : finrank F V = 2*g)
    (P : Factors F V) : Valid B P ↔
      (pairing B).orthogonal P.space = P.space ∧ finrank F P.space = 3*g := by
  constructor
  · intro hp
    have h := valid_dimension nd hv hp
    refine ⟨(Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm,h⟩
    · intro z hz
      exact LinearMap.BilinForm.mem_orthogonal_iff.mpr fun w hw => hp.2.2 _ _ _ _ _ _ hw hz
    · have hf := dimensionPerp (pairing_nondegenerate nd) P.space
      have ht : finrank F (Triple V) = finrank F V + (finrank F V + finrank F V) := by
        unfold Triple
        rw [finrank_prod,finrank_prod]
      rw [ht] at hf
      omega
  · rintro ⟨hl,h⟩
    obtain ⟨hc,ha,_⟩ := decomposition B nd refl P.space hl hv h
    rw [P.valuation_eq,P.units_eq] at hc
    rw [P.negative_eq] at ha
    refine ⟨hc,ha,?_⟩
    intro x u y x' u' y' hz hw
    have hm : (x',u',y') ∈ (pairing B).orthogonal P.space := hl.symm ▸ hw
    exact LinearMap.BilinForm.mem_orthogonal_iff.mp hm _ hz

/-- In particular for the Weil form over the binary field and every genus g. -/
def lagrangianEquiv (nd : B.Nondegenerate) (refl : B.IsRefl) (hv : finrank F V = 2*g) :
    {P : Factors F V // Valid B P} ≃
    {L : Submodule F (Triple V) // (pairing B).orthogonal L = L ∧ finrank F L = 3*g} :=
  Equiv.ofBijective (fun P => ⟨P.val.space,(valid_iff nd refl hv _).mp P.property⟩) (by
    constructor
    · intro P Q h
      exact Subtype.ext (space_injective (congrArg Subtype.val h))
    · rintro ⟨L,hL⟩
      obtain ⟨P,rfl⟩ := space_surjective L
      exact ⟨⟨P,(valid_iff nd refl hv _).mpr hL⟩,rfl⟩)

end Factors
end TwistCompatibility.Genus2.Dyadic
