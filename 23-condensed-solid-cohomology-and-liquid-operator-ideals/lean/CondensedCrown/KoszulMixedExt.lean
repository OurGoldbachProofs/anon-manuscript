import CondensedCrown.KoszulMixedDual

/-! First Ext of the infinite special fibre. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier CondensedApex.Division
open CondensedDeepExt.Solid hiding coord assemble assemble_coord
open CondensedFrontier.Internal DetectionAPI
open CondensedZenith.Koszul
open CondensedApex.Corona
namespace CondensedCrown.Weierstrass
local notation "A" => LightCondAb
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts HasDerivedCategory.standard

open CategoryTheory.Abelian CondensedAnalytic.LiquidTheory
variable {p : ℕ} {X Z Y : A}

def onPoints (e : X ≅ Y) : Points X ≃+ Points Y :=
  (Ext.addEquiv₀.symm.trans (extTargetIso _ e 0)).trans Ext.addEquiv₀

def evaluated (u : (X ⟶ Y) ≃+ Points Z) {W : A} (q : Z ⟶ W) : (X ⟶ Y) →+ Points W :=
  AddMonoidHom.mk' (fun v => u v ≫ q) (fun _ _ => by rw [map_add,Preadditive.add_comp])

/-- A scalar on the source of a pure pair gives the quotient of the point dual. -/
def scalar_ext {W : A} (h : Mono (p • 𝟙 X)) (v : Subsingleton (Ext.{0} X Y 1))
    (e : (X ⟶ Y) ≃+ Points Z) {q : Z ⟶ W} {w : (p • 𝟙 Z) ≫ q = 0}
    (s : (ShortComplex.mk (p • 𝟙 Z) q w).ShortExact) :
    Ext.{0} (cokernel (p • 𝟙 X)) Y 1 ≃+ Points W := by
  have : Epi q := s.epi_g
  have : Mono (p • 𝟙 Z) := s.mono_f
  refine sameCokernel _ (evaluated e q) (delta_onto h v) ?_ ?_
  · intro a
    have := point_projective
    obtain ⟨b,hb⟩ := e.surjective (Projective.factorThru a q)
    refine ⟨b,?_⟩
    change e b ≫ q = a
    rw [hb,Projective.factorThru_comp]
  intro b
  rw [delta_zero]
  change _ ↔ e b ≫ q = 0
  constructor
  · rintro ⟨a,rfl⟩
    rw [Preadditive.nsmul_comp,Category.id_comp,map_nsmul,
      ← Category.comp_id (e a),← Preadditive.comp_nsmul,Category.assoc,w,comp_zero]
  intro hb
  obtain ⟨a,ha⟩ := s.exact.lift' _ hb
  change a ≫ (p • 𝟙 Z) = e b at ha
  obtain ⟨u,rfl⟩ := e.surjective a
  refine ⟨u,e.injective ?_⟩
  rw [Preadditive.nsmul_comp,Category.id_comp,map_nsmul]
  rwa [Preadditive.comp_nsmul,Category.comp_id] at ha

lemma scalar_hom (h : Mono (p • 𝟙 Y)) : Subsingleton (cokernel (p • 𝟙 X) ⟶ Y) := by
  apply quotient_hom
  intro v hv
  apply (cancel_mono (p • 𝟙 Y)).mp
  rw [Preadditive.comp_nsmul,Category.comp_id,zero_comp]
  rwa [Preadditive.nsmul_comp,Category.id_comp] at hv

theorem line_pure (hp : 2 ≤ p) :
    PureExt (specialLine p) (Adic p) 1 (Terms (ZMod p)) := by
  let h := line_exact hp
  have m : Mono (p • 𝟙 (series p)) := h.mono_f
  let t := scalar_ext m (series_ext hp 0) (seriesDual hp)
    (q := Null.map (cokernel.π (mulAdic p))) (w := (scaled Null p).zero) (scaled_exact hp Null)
  exact pure_move (extSourceIso _ (quotientIso h.exact h.epi_g).symm)
    (pure_one (scalar_hom (adic_mono hp))
      ((t.trans (onPoints (null_residue hp))).trans (pointDiscrete _))
      (fun n => quotient_high m n (series_ext hp n) (series_ext hp (n+1))))

end CondensedCrown.Weierstrass
