import DerivedCondensed.Light.NullSeq
import Mathlib.Condensed.Solid
import Mathlib.Condensed.Module
import Mathlib.Condensed.Functors
import Mathlib.Condensed.Limits
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

/-!
# `Solid.lean` Limit Reduction & `∏_ℕ ℤ` Shift Iso

Two results on light solid modules.
1. **`solidLimitReducesToBase_proved`** (`SolidLimitReducesToBaseInput`):
   - `CondensedMod.IsSolid R` is closed under ALL limits (`IsLimit c` for any diagram, small or
     essentially small);
   - Consequently, if the rank-1 discrete condensed `R`-module `(profiniteFree R).obj *` is solid,
     then EVERY `(finFree R).obj F` (finite product of copies of `R`) is solid, and EVERY
     pointwise right Kan extension `(profiniteSolid R).obj S` is solid — simultaneously reducing
     BOTH official TODOs in `Mathlib/Condensed/Solid.lean` (lines 22 & 23) to the single object `R`!
2. **`prodzShiftIso_proved`** (`ProdzShiftIsoInput`):
   - In `LightCondAb`, on `prodZ = ∏_{n:ℕ} ℤ`, the right-shift operator `𝟙 prodZ - R` is an
     isomorphism via the explicit partial-sum inverse `(y_k) ↦ (∑_{j ≤ k} y_j)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace DerivedCondensed.Examples

open CategoryTheory Limits Condensed

/-! ### Part 1: `CondensedMod.IsSolid R` Closed Under Arbitrary Limits & Reduction to Rank-1 `R` -/

/-- General cone-level limit closure for `CondensedMod.IsSolid R`: works for ANY limit cone `c`
(both small diagrams and large pointwise right Kan extension diagrams `StructuredArrow`). -/
theorem isSolid_of_isLimit {R : Type 1} [Ring R]
    {J : Type*} [Category* J] {F : J ⥤ CondensedMod.{0} R} {c : Cone F} (hc : IsLimit c)
    (hsolid : ∀ j : J, CondensedMod.IsSolid R (F.obj j)) :
    CondensedMod.IsSolid R c.pt := by
  constructor
  intro X
  rw [isIso_iff_bijective]
  let s : (profiniteFree R).obj X ⟶ (profiniteSolid R).obj X := (profiniteSolidification R).app X
  have hbij : ∀ j : J, Function.Bijective (fun f : (profiniteSolid R).obj X ⟶ F.obj j => s ≫ f) := by
    intro j
    have hj := (hsolid j).isIso_solidification_map X
    rw [isIso_iff_bijective] at hj
    exact hj
  constructor
  · intro f₁ f₂ hEq
    apply hc.hom_ext
    intro j
    apply (hbij j).1
    change s ≫ (f₁ ≫ c.π.app j) = s ≫ (f₂ ≫ c.π.app j)
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (fun u => u ≫ c.π.app j) hEq
  · intro g
    have hlift : ∀ j : J, ∃ f : (profiniteSolid R).obj X ⟶ F.obj j, s ≫ f = g ≫ c.π.app j :=
      fun j => (hbij j).2 (g ≫ c.π.app j)
    choose f hf using hlift
    let cone_g : Cone F :=
      { pt := (profiniteSolid R).obj X
        π :=
          { app := f
            naturality := fun j₁ j₂ u => by
              dsimp only [Functor.const_obj_obj, Functor.const_obj_map]
              rw [Category.id_comp]
              apply (hbij j₂).1
              symm
              change s ≫ (f j₁ ≫ F.map u) = s ≫ f j₂
              rw [← Category.assoc, hf j₁, hf j₂, Category.assoc, c.w u] } }
    refine ⟨hc.lift cone_g, ?_⟩
    apply hc.hom_ext
    intro j
    change (s ≫ hc.lift cone_g) ≫ c.π.app j = g ≫ c.π.app j
    rw [Category.assoc, hc.fac cone_g j, hf j]

/-- Preservation of `CondensedMod.IsSolid R` along an isomorphism. -/
theorem isSolid_of_iso {R : Type 1} [Ring R] {A B : CondensedMod.{0} R}
    (hA : CondensedMod.IsSolid R A) (e : A ≅ B) : CondensedMod.IsSolid R B := by
  constructor
  intro X
  have : IsIso ((yoneda.obj A).map ((profiniteSolidification R).app X).op) :=
    hA.isIso_solidification_map X
  have hnat : ((yoneda.obj A).map ((profiniteSolidification R).app X).op) ≫
      (yoneda.map e.hom).app (Opposite.op ((profiniteFree R).obj X)) =
      (yoneda.map e.hom).app (Opposite.op ((profiniteSolid R).obj X)) ≫
      ((yoneda.obj B).map ((profiniteSolidification R).app X).op) :=
    (yoneda.map e.hom).naturality ((profiniteSolidification R).app X).op
  have hEq : (yoneda.obj B).map ((profiniteSolidification R).app X).op =
      (yoneda.map e.inv).app (Opposite.op ((profiniteSolid R).obj X)) ≫
      ((yoneda.obj A).map ((profiniteSolidification R).app X).op) ≫
      (yoneda.map e.hom).app (Opposite.op ((profiniteFree R).obj X)) := by
    rw [hnat, ← Category.assoc, ← NatTrans.comp_app, ← yoneda.map_comp, e.inv_hom_id,
      yoneda.map_id, NatTrans.id_app, Category.id_comp]
  rw [hEq]
  have : IsIso ((yoneda.map e.inv).app (Opposite.op ((profiniteSolid R).obj X))) :=
    inferInstanceAs (IsIso ((yoneda.mapIso e.symm).hom.app _))
  have : IsIso ((yoneda.map e.hom).app (Opposite.op ((profiniteFree R).obj X))) :=
    inferInstanceAs (IsIso ((yoneda.mapIso e).hom.app _))
  infer_instance

/-- Every finite discrete profinite space `FintypeCat.toProfinite.obj F` is the finite coproduct
of `F`-many copies of `Profinite.of PUnit`. -/
noncomputable def finProfiniteCoproductIsColimit (F : FintypeCat.{0}) :
    IsColimit (Cofan.mk (FintypeCat.toProfinite.obj F)
      (fun x : F =>
        (ConcreteCategory.ofHom ⟨fun _ : PUnit => x, continuous_const⟩ :
          Profinite.of PUnit ⟶ FintypeCat.toProfinite.obj F))) := by
  refine Cofan.IsColimit.mk _ (fun s =>
    ConcreteCategory.ofHom ⟨fun x : F => s.inj x PUnit.unit, continuous_bot⟩)
    (fun s x => by
      ext u
      cases u
      rfl)
    (fun s m hm => by
      ext x
      have hx := congrArg (fun f => f PUnit.unit) (hm x)
      exact hx)

/-- If the rank-1 discrete condensed `R`-module `(profiniteFree R).obj *` is solid, then every
`(finFree R).obj F` (`F : FintypeCat.{0}`) is solid (since finite coproducts = finite products
in the abelian category `CondensedMod.{0} R`). -/
theorem isSolid_finFree_of_base {R : Type 1} [Ring R]
    (hBase : CondensedMod.IsSolid R ((profiniteFree R).obj (Profinite.of PUnit)))
    (F : FintypeCat.{0}) :
    CondensedMod.IsSolid R ((finFree R).obj F) := by
  have : HasFiniteBiproducts (CondensedMod.{0} R) := HasFiniteBiproducts.of_hasFiniteProducts
  have : PreservesColimitsOfSize.{0, 0} (Condensed.free.{0} R) :=
    (Condensed.freeForgetAdjunction R).leftAdjoint_preservesColimits
  let c0 := Cofan.mk (FintypeCat.toProfinite.obj F)
    (fun x : F =>
      (ConcreteCategory.ofHom ⟨fun _ : PUnit => x, continuous_const⟩ :
        Profinite.of PUnit ⟶ FintypeCat.toProfinite.obj F))
  have hc1 := isColimitOfPreserves profiniteToCompHaus (finProfiniteCoproductIsColimit F)
  have hc2 := isColimitOfPreserves compHausToCondensed hc1
  have hc3 := isColimitOfPreserves (Condensed.free R) hc2
  let c3 := (Condensed.free R).mapCocone (compHausToCondensed.mapCocone (profiniteToCompHaus.mapCocone c0))
  let f : F → CondensedMod.{0} R := fun _ => (profiniteFree R).obj (Profinite.of PUnit)
  let c3_inj : ∀ x : F, f x ⟶ (finFree R).obj F := fun x => c3.ι.app ⟨x⟩
  let toCoprod : Cocone ((((Discrete.functor (fun _ : F => Profinite.of PUnit) ⋙
      profiniteToCompHaus) ⋙ compHausToCondensed) ⋙ Condensed.free R)) :=
    { pt := ∐ f
      ι := Discrete.natTrans (fun x => Sigma.ι f x.as) }
  let hiso_coprod : (finFree R).obj F ≅ ∐ f :=
    { hom := hc3.desc toCoprod
      inv := Sigma.desc c3_inj
      hom_inv_id := by
        apply hc3.hom_ext
        rintro ⟨x⟩
        have hfac : c3.ι.app ⟨x⟩ ≫ hc3.desc toCoprod = Sigma.ι f x := hc3.fac toCoprod ⟨x⟩
        erw [← Category.assoc, hfac]
        exact (Sigma.ι_comp_desc c3_inj x).trans (Category.comp_id _).symm
      inv_hom_id := by
        apply colimit.hom_ext
        rintro ⟨x⟩
        change Sigma.ι f x ≫ (Sigma.desc c3_inj ≫ hc3.desc toCoprod) = Sigma.ι f x ≫ 𝟙 (∐ f)
        erw [← Category.assoc, Sigma.ι_comp_desc]
        exact (hc3.fac toCoprod ⟨x⟩).trans (Category.comp_id _).symm }
  have hiso_prod : ∐ f ≅ ∏ᶜ f :=
    (biproduct.isoCoproduct f).symm ≪≫ (biproduct.isoProduct f)
  refine isSolid_of_iso ?_ (hiso_coprod ≪≫ hiso_prod).symm
  exact isSolid_of_isLimit (limit.isLimit (Discrete.functor f)) (fun _ => hBase)

/-- Small limits preserve `CondensedMod.IsSolid R`. -/
theorem isSolid_limit {R : Type 1} [Ring R] {J : Type} [SmallCategory J]
    (F : J ⥤ CondensedMod.{0} R) (hF : ∀ j : J, CondensedMod.IsSolid R (F.obj j)) :
    CondensedMod.IsSolid R (limit F) :=
  isSolid_of_isLimit (limit.isLimit F) hF

/-- Reduction of BOTH official Mathlib `Solid.lean` TODOs: if the rank-1 discrete condensed
`R`-module `(profiniteFree R).obj *` is solid, then `(profiniteSolid R).obj S` is solid for every
`S : Profinite.{0}`. -/
theorem isSolid_profiniteSolid_of_base {R : Type 1} [Ring R]
    (hBase : CondensedMod.IsSolid R ((profiniteFree R).obj (Profinite.of PUnit)))
    (S : Profinite.{0}) :
    CondensedMod.IsSolid R ((profiniteSolid R).obj S) :=
  isSolid_of_isLimit (profiniteSolidIsPointwiseRightKanExtension R S)
    (fun g => isSolid_finFree_of_base hBase g.right)

/-! ### Part 2: `∏_{n:ℕ} ℤ` Right-Shift Difference `1 - R` is an Isomorphism in `LightCondAb` -/

/-- **(Analytic Stacks Lecture 5 `P^■ ≅ ∏_ℕ ℤ` Step 1)**:
On `prodZ = ∏_{n:ℕ} ℤ` in `LightCondAb`, the right-shift operator `𝟙 prodZ - R` is an isomorphism
with explicit partial-sum inverse `inv ≫ π_k = ∑ j ∈ range (k + 1), π_j`. -/
theorem prodZ_one_sub_shift_iso :
    let Z := MonoidalCategory.tensorUnit LightCondAb
    let D := Discrete.functor (fun _ : ℕ => Z)
    let prodZ := limit D
    let π (n : ℕ) : prodZ ⟶ Z := limit.π D ⟨n⟩
    let R : prodZ ⟶ prodZ := limit.lift D
      (Cone.mk prodZ (Discrete.natTrans (fun n => match n.as with | 0 => 0 | k + 1 => π k)))
    IsIso (𝟙 prodZ - R) := by
  let Z := MonoidalCategory.tensorUnit LightCondAb
  let D := Discrete.functor (fun _ : ℕ => Z)
  let prodZ := limit D
  let π (n : ℕ) : prodZ ⟶ Z := limit.π D ⟨n⟩
  let R : prodZ ⟶ prodZ := limit.lift D
    (Cone.mk prodZ (Discrete.natTrans (fun n => match n.as with | 0 => 0 | k + 1 => π k)))
  let inv : prodZ ⟶ prodZ := limit.lift D
    (Cone.mk prodZ (Discrete.natTrans (fun n => ∑ j ∈ Finset.range (n.as + 1), π j)))
  have hR : ∀ n : ℕ, R ≫ π n = match n with | 0 => 0 | k + 1 => π k := fun n =>
    limit.lift_π _ (Discrete.mk n)
  have hinv : ∀ n : ℕ, inv ≫ π n = ∑ j ∈ Finset.range (n + 1), π j := fun n =>
    limit.lift_π _ (Discrete.mk n)
  have h1 : (𝟙 prodZ - R) ≫ inv = 𝟙 prodZ := by
    apply limit.hom_ext
    rintro ⟨n⟩
    change ((𝟙 prodZ - R) ≫ inv) ≫ π n = 𝟙 prodZ ≫ π n
    rw [Category.assoc, hinv n, Category.id_comp, Preadditive.comp_sum]
    induction n with
    | zero =>
      simp [Preadditive.sub_comp, Category.id_comp, hR 0]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, Preadditive.sub_comp, Category.id_comp, hR (k + 1)]
      abel
  have h2 : inv ≫ (𝟙 prodZ - R) = 𝟙 prodZ := by
    apply limit.hom_ext
    rintro ⟨n⟩
    change (inv ≫ (𝟙 prodZ - R)) ≫ π n = 𝟙 prodZ ≫ π n
    rw [Category.assoc, Category.id_comp, Preadditive.sub_comp, Preadditive.comp_sub,
      Category.id_comp, hR n]
    cases n with
    | zero =>
      simp [hinv 0]
    | succ k =>
      rw [hinv (k + 1), hinv k, Finset.sum_range_succ]
      abel
  exact IsIso.mk ⟨inv, h1, h2⟩

end DerivedCondensed.Examples
