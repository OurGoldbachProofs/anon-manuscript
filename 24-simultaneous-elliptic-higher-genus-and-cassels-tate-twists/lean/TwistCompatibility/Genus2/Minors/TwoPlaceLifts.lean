import TwistCompatibility.Genus2.Minors.Dyadic

noncomputable section
namespace TwistCompatibility.Genus2.Dyadic
open Module Submodule LinearMap

variable {F X Y Z : Type} [Field F]
  [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]

/-- A linear relation with domain D and vertical kernel K gives a quotient map. -/
theorem quotient_lift (D : Submodule F X) (K : Submodule F Y) (R : X → Y → Prop)
    (hd : ∀ x, x ∈ D ↔ ∃ u, R x u)
    (hk : ∀ u, u ∈ K ↔ R 0 u)
    (ha : ∀ {x y u v}, R x u → R y v → R (x + y) (u + v))
    (hs : ∀ (r : F) {x u}, R x u → R (r • x) (r • u)) :
    ∃ f : D →ₗ[F] Y ⧸ K, ∀ x u, R x u ↔ ∃ hx : x ∈ D, K.mkQ u = f ⟨x,hx⟩ := by
  choose g hg using fun x : D => (hd x).mp x.property
  have uniq {x u v} (hu : R x u) (hv : R x v) : K.mkQ u = K.mkQ v := by
    apply (Submodule.Quotient.eq K).mpr
    apply (hk _).mpr
    simpa only [neg_one_smul, add_neg_cancel, ← sub_eq_add_neg] using ha hu (hs (-1) hv)
  let f : D →ₗ[F] Y ⧸ K := {
    toFun x := K.mkQ (g x)
    map_add' x y := by
      rw [← map_add]
      exact uniq (hg (x+y)) (ha (hg x) (hg y))
    map_smul' r x := by
      change K.mkQ _ = r • K.mkQ _
      rw [← map_smul]
      exact uniq (hg (r • x)) (hs r (hg x)) }
  refine ⟨f, fun x u => ⟨fun h => ?_, ?_⟩⟩
  · have hx := (hd x).mpr ⟨u,h⟩
    exact ⟨hx, uniq h (hg ⟨x,hx⟩)⟩
  · rintro ⟨hx,he⟩
    have hm : u - g ⟨x,hx⟩ ∈ K := (Submodule.Quotient.eq K).mp he
    simpa using ha ((hk _).mp hm) (hg ⟨x,hx⟩)

/-- Pull a quotient-valued graph back along two coordinate projections. -/
def liftSpace (p : Z →ₗ[F] X) (q : Z →ₗ[F] Y) {D : Submodule F X} {K : Submodule F Y}
    (f : D →ₗ[F] Y ⧸ K) : Submodule F Z where
  carrier := {z | ∃ hz : p z ∈ D, K.mkQ (q z) = f ⟨p z,hz⟩}
  zero_mem' := by
    refine ⟨by simp, ?_⟩
    simp
    exact (map_zero f).symm
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    have hz : p (x+y) ∈ D := by rw [map_add]; exact D.add_mem hx hy
    refine ⟨hz,?_⟩
    have h : (⟨p (x+y),hz⟩ : D) = ⟨p x,hx⟩ + (⟨p y,hy⟩ : D) := Subtype.ext (map_add p x y)
    rw [h,map_add,map_add,map_add,hx',hy']
  smul_mem' := by
    rintro r x ⟨hx,hx'⟩
    have hz : p (r • x) ∈ D := by rw [map_smul]; exact D.smul_mem r hx
    refine ⟨hz,?_⟩
    have h : (⟨p (r • x),hz⟩ : D) = r • (⟨p x,hx⟩ : D) := Subtype.ext (map_smul p r x)
    rw [h,map_smul,map_smul,map_smul,hx']

variable {V : Type} [AddCommGroup V] [Module F V]

/-- The admissible pairs (a,c) for the unit-coordinate equation. -/
def admissible {D N : Submodule F V} (α : D →ₗ[F] V ⧸ N) : Submodule F (V × V) :=
  liftSpace (LinearMap.snd _ _ _) (LinearMap.fst _ _ _) α

theorem admissible_iff {D N : Submodule F V} (α : D →ₗ[F] V ⧸ N) (x y : V) :
    (x,y) ∈ admissible α ↔ ∃ hy : y ∈ D, N.mkQ x = α ⟨y,hy⟩ := Iff.rfl

/-- The two coefficients only take values modulo their respective kernels. -/
structure Factors (F V : Type) [Field F] [AddCommGroup V] [Module F V] where
  units : Submodule F V
  valuation : Submodule F V
  negative : Submodule F V
  a₀ : valuation →ₗ[F] V ⧸ negative
  b₀ : admissible a₀ →ₗ[F] V ⧸ units

namespace Factors

def space (P : Factors F V) : Submodule F (Triple V) := liftSpace ac b P.b₀

theorem space_iff (P : Factors F V) (x u y : V) :
    (x,u,y) ∈ P.space ↔ ∃ h : (x,y) ∈ admissible P.a₀, P.units.mkQ u = P.b₀ ⟨(x,y),h⟩ :=
  Iff.rfl

theorem admissible_eq (P : Factors F V) : admissible P.a₀ = P.space.map ac := by
  ext ⟨x,y⟩
  constructor
  · intro h
    obtain ⟨u,hu⟩ := P.units.mkQ_surjective (P.b₀ ⟨(x,y),h⟩)
    exact ⟨(x,u,y),⟨h,hu⟩,rfl⟩
  · rintro ⟨z,hz,h⟩
    rw [← h]
    exact (P.space_iff z.1 z.2.1 z.2.2 |>.mp hz).choose

theorem units_eq (P : Factors F V) : K5 P.space = P.units := by
  ext u
  change (0,u,0) ∈ P.space ↔ _
  rw [space_iff]
  have h : (0,0) ∈ admissible P.a₀ := (admissible P.a₀).zero_mem
  have hzero : P.b₀ ⟨(0,0),h⟩ = 0 := map_zero P.b₀
  exact ⟨fun ⟨_,e⟩ => (Submodule.Quotient.mk_eq_zero P.units).mp (e.trans hzero),
    fun hu => ⟨h, ((Submodule.Quotient.mk_eq_zero P.units).mpr hu).trans hzero.symm⟩⟩

theorem valuation_eq (P : Factors F V) : C P.space = P.valuation := by
  ext y
  constructor
  · rintro ⟨⟨x,u,v⟩,hz,rfl⟩
    obtain ⟨h,_⟩ := (P.space_iff x u v).mp hz
    exact ((admissible_iff _ _ _).mp h).choose
  · intro h
    obtain ⟨x,hx⟩ := P.negative.mkQ_surjective (P.a₀ ⟨y,h⟩)
    have hm : (x,y) ∈ admissible P.a₀ := ⟨h,hx⟩
    obtain ⟨u,hu⟩ := P.units.mkQ_surjective (P.b₀ ⟨(x,y),hm⟩)
    exact ⟨(x,u,y),⟨hm,hu⟩,rfl⟩

theorem negative_eq (P : Factors F V) : A P.space = P.negative := by
  ext x
  have hzero : P.a₀ ⟨0,P.valuation.zero_mem⟩ = 0 := map_zero P.a₀
  constructor
  · rintro ⟨⟨w,u,y⟩,⟨hz,hy⟩,rfl⟩
    change y = 0 at hy
    subst y
    obtain ⟨h,_⟩ := (P.space_iff w u 0).mp hz
    obtain ⟨_,e⟩ := (admissible_iff _ _ _).mp h
    exact (Submodule.Quotient.mk_eq_zero P.negative).mp (e.trans hzero)
  · intro hx
    have hm : (x,0) ∈ admissible P.a₀ :=
      ⟨P.valuation.zero_mem, ((Submodule.Quotient.mk_eq_zero P.negative).mpr hx).trans hzero.symm⟩
    obtain ⟨u,hu⟩ := P.units.mkQ_surjective (P.b₀ ⟨(x,0),hm⟩)
    exact ⟨(x,u,0),⟨⟨hm,hu⟩,rfl⟩,rfl⟩

end Factors
end TwistCompatibility.Genus2.Dyadic
