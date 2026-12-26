import TwistCompatibility.Genus2.Minors.TwoPlaceFactored

noncomputable section
namespace TwistCompatibility.Genus2.Dyadic.Factors
open Module Submodule LinearMap Greedy

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
  {ι : Type} {W : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]

/-- Global coefficients of the sign, the dyadic uniformizer and the old odd primes. -/
abbrev Support (V ι : Type) := V × V × (ι → V)

def signPlane (R : Submodule F V) : Submodule F (Support V ι) :=
  R.comap (LinearMap.fst _ _ _)

variable (R : Submodule F V) (π : ∀ i, Support V ι →ₗ[F] W i)
  (ρ : Support V ι →ₗ[F] Triple V) (Q : Factors F V)

section Baseline

variable (U : ∀ i, Submodule F (W i))
  (units : ∀ i x, π i x ∈ U i ↔ x.2.2 i = 0)
  (dyadic : ∀ x y, ρ (x,y,0) = (x,0,y))

include units in
theorem old_unit_condition (x : Support V ι) :
    x ∈ solution (signPlane R) π U ↔ x.1 ∈ R ∧ x.2.2 = 0 := by
  simp only [solution,mem_inf,mem_iInf,mem_comap,units]
  exact and_congr_right fun _ => ⟨fun h => funext h, fun h i => congrFun h i⟩

include units dyadic in
theorem virtual_projection :
    (solution (signPlane R) π U).map ρ = (virtual R).space ∧
    solution (signPlane R) π U ⊓ ker ρ = ⊥ := by
  constructor
  · ext ⟨x,u,y⟩
    rw [virtual_iff]
    constructor
    · rintro ⟨⟨a₁,c₁,f⟩,hz,he⟩
      obtain ⟨ha,hf⟩ := (old_unit_condition R π U units _).mp hz
      change f = 0 at hf
      subst f
      rw [dyadic] at he
      obtain ⟨rfl,e⟩ := Prod.mk.inj he
      exact ⟨ha,(Prod.mk.inj e).1.symm⟩
    · rintro ⟨hx,rfl⟩
      exact ⟨(x,y,0),(old_unit_condition R π U units _).mpr ⟨hx,rfl⟩,dyadic x y⟩
  · apply (Submodule.eq_bot_iff _).mpr
    rintro ⟨x,y,f⟩ ⟨hz,hm⟩
    have hf : f = 0 := ((old_unit_condition R π U units _).mp hz).2
    subst f
    change ρ (x,y,0) = 0 at hm
    rw [dyadic] at hm
    change (x,(0 : V),y) = (0,0,0) at hm
    obtain ⟨rfl,e⟩ := Prod.mk.inj hm
    have hy := (Prod.mk.inj e).2
    subst y
    rfl

include units dyadic in
theorem initial_score [FiniteDimensional F V] [Fintype ι] :
    score (signPlane R ⊓ Q.space.comap ρ) π U =
      finrank F (ker (discrepancy (virtual R) Q)) := by
  obtain ⟨hi,hk⟩ := virtual_projection R π ρ U units dyadic
  have hh : solution (signPlane R ⊓ Q.space.comap ρ) π U =
      solution (signPlane R) π U ⊓ Q.space.comap ρ := by
    unfold solution
    exact inf_right_comm _ _ _
  rw [score,hh,impose,hi,hk,finrank_bot,add_zero,virtual_intersection]

end Baseline

variable [Fintype ι] {B : LinearMap.BilinForm F V} {G : ∀ i, LinearMap.BilinForm F (W i)}
  (valid : Valid B Q)
  (recip : ∀ x ∈ signPlane R, ∀ y ∈ signPlane R,
    pairing B (ρ x) (ρ y) + ∑ i, G i (π i x) (π i y) = 0)

include valid recip in
theorem remaining_reciprocity :
    ∀ x ∈ signPlane R ⊓ Q.space.comap ρ, ∀ y ∈ signPlane R ⊓ Q.space.comap ρ,
      ∑ i, G i (π i x) (π i y) = 0 := by
  intro x hx y hy
  have h : pairing B (ρ x) (ρ y) = 0 := valid.2.2 _ _ _ _ _ _ hx.2 hy.2
  have e := recip x hx.1 y hy.1
  rw [h,zero_add] at e
  exact e

variable (D : ∀ i, Pair (G i))

/-- The full binary minimum with prescribed real and dyadic conditions. -/
def minimum := sInf (Set.range fun z => score (signPlane R ⊓ Q.space.comap ρ) π (selected D z))

variable [FiniteDimensional F V] [∀ i, FiniteDimensional F (W i)]
  (nd : ∀ i, (G i).Nondegenerate) (refl : ∀ i, (G i).IsRefl)

include valid recip nd refl in
theorem greedy_bound (U : ∀ i, Submodule F (W i))
    (units : ∀ i x, π i x ∈ U i ↔ x.2.2 i = 0)
    (dyadic : ∀ x y, ρ (x,y,0) = (x,0,y))
    (hi : ∀ i, U i ≤ (G i).orthogonal (U i)) (hk : ∀ i, (D i).common ≤ U i) :
    minimum R π ρ Q D ≤ finrank F (ker (discrepancy (virtual R) Q)) + ∑ i, (D i).rank / 2 := by
  obtain ⟨z,hz⟩ := greedy _ _ (remaining_reciprocity R π ρ Q valid recip) D nd refl U hi hk
  rw [initial_score R π ρ Q U units dyadic] at hz
  exact le_trans (Nat.sInf_le ⟨z,rfl⟩) hz

include valid recip nd refl in
theorem minimum_eq_common (hr : ∀ i, (D i).rank ≤ 1) :
    minimum R π ρ Q D =
      score (signPlane R ⊓ Q.space.comap ρ) π (fun i => (D i).common) :=
  (rank_one_exact _ _ (remaining_reciprocity R π ρ Q valid recip) D nd refl hr).csInf_eq

include valid recip nd refl in
/-- The forced kernel splits into the projection kernel and the two quotient equations. -/
theorem minimum_by_factors (hr : ∀ i, (D i).rank ≤ 1) :
    let S := solution (signPlane R) π (fun i => (D i).common)
    let P := subspaceEquiv.symm (S.map ρ)
    minimum R π ρ Q D = overlap P Q + finrank F (S ⊓ ker ρ : Submodule F (Support V ι)) := by
  intro S P
  have hi : S.map ρ = P.space := (subspaceEquiv.apply_symm_apply (S.map ρ)).symm
  rw [minimum_eq_common R π ρ Q valid recip D nd refl hr,← local_score ρ S P Q hi,score]
  have hs : solution (signPlane R ⊓ Q.space.comap ρ) π (fun i => (D i).common) =
      S ⊓ Q.space.comap ρ := inf_right_comm _ _ _
  rw [hs]

end TwistCompatibility.Genus2.Dyadic.Factors
