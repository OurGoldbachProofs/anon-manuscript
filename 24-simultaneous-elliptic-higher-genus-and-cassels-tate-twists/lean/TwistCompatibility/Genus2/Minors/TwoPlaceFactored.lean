import TwistCompatibility.Genus2.Minors.TwoPlaceEquivalence
import TwistCompatibility.Genus2.Minors.Greedy

noncomputable section
namespace TwistCompatibility.Genus2.Dyadic.Factors
open Module Submodule LinearMap

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

/-- First impose both restrictions on (a,c). -/
def joint (P Q : Factors F V) : Submodule F (V × V) :=
  admissible P.a₀ ⊓ admissible Q.a₀

def coarsen {K N : Submodule F V} (h : K ≤ N) : (V ⧸ K) →ₗ[F] V ⧸ N :=
  K.mapQ N LinearMap.id (by rw [comap_id]; exact h)

/-- Both unit coordinates are compared in the quotient by the sum. -/
def discrepancy (P Q : Factors F V) : joint P Q →ₗ[F] V ⧸ (P.units ⊔ Q.units : Submodule F V) :=
  (coarsen le_sup_left).comp (P.b₀.comp (Submodule.inclusion inf_le_left)) -
  (coarsen le_sup_right).comp (Q.b₀.comp (Submodule.inclusion inf_le_right))

theorem discrepancy_zero (P Q : Factors F V) (z : joint P Q) {u v : V}
    (hu : P.units.mkQ u = P.b₀ ⟨z.val,z.property.1⟩)
    (hv : Q.units.mkQ v = Q.b₀ ⟨z.val,z.property.2⟩) :
    discrepancy P Q z = 0 ↔ u - v ∈ P.units ⊔ Q.units := by
  change coarsen (le_sup_left (a := P.units) (b := Q.units)) (P.b₀ ⟨z.val,z.property.1⟩) -
    coarsen (le_sup_right (a := P.units) (b := Q.units)) (Q.b₀ ⟨z.val,z.property.2⟩) = 0 ↔ _
  rw [sub_eq_zero,← hu,← hv]
  exact Submodule.Quotient.eq _

theorem solved_iff (P Q : Factors F V) (z : joint P Q) :
    z ∈ ker (discrepancy P Q) ↔ z.val ∈ (P.space ⊓ Q.space).map ac := by
  rw [mem_ker,compatible P.space Q.space z.val.1 z.val.2,P.units_eq,Q.units_eq]
  constructor
  · intro h
    obtain ⟨u,hu⟩ := P.units.mkQ_surjective (P.b₀ ⟨z.val,z.property.1⟩)
    obtain ⟨v,hv⟩ := Q.units.mkQ_surjective (Q.b₀ ⟨z.val,z.property.2⟩)
    exact ⟨u,v,⟨z.property.1,hu⟩,⟨z.property.2,hv⟩,(discrepancy_zero P Q z hu hv).mp h⟩
  · rintro ⟨u,v,hu,hv,h⟩
    obtain ⟨_,eu⟩ := (P.space_iff _ _ _).mp hu
    obtain ⟨_,ev⟩ := (Q.space_iff _ _ _).mp hv
    exact (discrepancy_zero P Q z eu ev).mpr h

theorem projection (P Q : Factors F V) :
    (P.space ⊓ Q.space).map ac = (ker (discrepancy P Q)).map (joint P Q).subtype := by
  ext w
  constructor
  · intro h
    have hw : w ∈ joint P Q := by
      unfold joint
      rw [P.admissible_eq,Q.admissible_eq]
      exact ⟨map_mono inf_le_left h,map_mono inf_le_right h⟩
    exact ⟨⟨w,hw⟩,(solved_iff P Q ⟨w,hw⟩).mpr h,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact (solved_iff P Q z).mp hz

/-- Real sign plane R, all odd places at the unit endpoint. -/
def virtual (R : Submodule F V) : Factors F V := ⟨⊥,⊤,R,0,0⟩

theorem virtual_iff (R : Submodule F V) (x u y : V) :
    (x,u,y) ∈ (virtual R).space ↔ x ∈ R ∧ u = 0 := by
  rw [space_iff]
  constructor
  · rintro ⟨h,hu⟩
    obtain ⟨_,hx⟩ := (admissible_iff _ _ _).mp h
    exact ⟨(Submodule.Quotient.mk_eq_zero R).mp hx,
      (Submodule.Quotient.mk_eq_zero (⊥ : Submodule F V)).mp hu⟩
  · rintro ⟨hx,rfl⟩
    exact ⟨⟨mem_top,(Submodule.Quotient.mk_eq_zero R).mpr hx⟩,map_zero _⟩

theorem virtual_valid {B : LinearMap.BilinForm F V} {R : Submodule F V}
    (hR : R = B.orthogonal R) : Valid B (virtual R) := by
  refine ⟨LinearMap.BilinForm.orthogonal_bot.symm,hR,?_⟩
  intro x u y x' u' y' hz hz'
  obtain ⟨hx,rfl⟩ := (virtual_iff R _ _ _).mp hz
  obtain ⟨hx',rfl⟩ := (virtual_iff R _ _ _).mp hz'
  have h := LinearMap.BilinForm.mem_orthogonal_iff.mp (hR ▸ hx' : x' ∈ B.orthogonal R) x hx
  simp [h]

theorem pairing_alternating {B : LinearMap.BilinForm F V} (alt : B.IsAlt) :
    (pairing B).IsAlt := by
  intro z
  rw [pairing_apply,alt.self_eq_zero,zero_add,← alt.neg_eq z.2.1 z.2.2,add_neg_cancel]

variable [FiniteDimensional F V]

/-- Intersection dimension computed solely from the two factorizations. -/
def overlap (P Q : Factors F V) : ℕ :=
  finrank F (ker (discrepancy P Q)) + finrank F (P.units ⊓ Q.units : Submodule F V)

theorem intersection (P Q : Factors F V) :
    finrank F (P.space ⊓ Q.space : Submodule F (Triple V)) = overlap P Q := by
  rw [intersection_dimension,P.units_eq,Q.units_eq,projection,finrank_map_subtype_eq]
  rfl

theorem virtual_intersection (R : Submodule F V) (P : Factors F V) :
    finrank F ((virtual R).space ⊓ P.space : Submodule F (Triple V)) =
      finrank F (ker (discrepancy (virtual R) P)) := by
  rw [intersection,overlap]
  change _ + finrank F (⊥ ⊓ P.units : Submodule F V) = _
  rw [bot_inf_eq,finrank_bot,add_zero]

/-- Pullback through localization adds exactly the projection kernel. -/
theorem local_score {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    (π : U →ₗ[F] Triple V) (S : Submodule F U) (P Q : Factors F V) (hp : S.map π = P.space) :
    finrank F (S ⊓ Q.space.comap π : Submodule F U) =
      overlap P Q + finrank F (S ⊓ ker π : Submodule F U) := by
  rw [Greedy.impose,hp,intersection]

/-- Starting with the two binary Lagrangians, solve in the quotient coordinates
returned by the inverse of the classification equivalence. -/
theorem binary_intersection {U : Type} [AddCommGroup U] [Module (ZMod 2) U]
    [FiniteDimensional (ZMod 2) U] {g : ℕ} {B : LinearMap.BilinForm (ZMod 2) U}
    (nd : B.Nondegenerate) (alt : B.IsAlt) (hv : finrank (ZMod 2) U = 2*g)
    (L M : {S : Submodule (ZMod 2) (Triple U) //
      (pairing B).orthogonal S = S ∧ finrank (ZMod 2) S = 3*g}) :
    let e := lagrangianEquiv nd alt.isRefl hv
    finrank (ZMod 2) (L.val ⊓ M.val : Submodule (ZMod 2) (Triple U)) =
      overlap (e.symm L).val (e.symm M).val := by
  intro e
  have h (S) : (e.symm S).val.space = S.val := congrArg Subtype.val (e.apply_symm_apply S)
  rw [← intersection,h L,h M]

end TwistCompatibility.Genus2.Dyadic.Factors
