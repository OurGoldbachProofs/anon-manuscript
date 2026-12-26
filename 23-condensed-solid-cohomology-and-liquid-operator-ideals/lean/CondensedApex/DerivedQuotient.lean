import CondensedApex.AcyclicCover
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
namespace CondensedApex.Cohomology
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
open CategoryTheory.Abelian CondensedDeepExt.Solid
open CondensedFrontier.Tensor.Resolution
attribute [local instance] HasDerivedCategory.standard
variable {J : Type} [SmallCategory J] {X Y V : A}

variable [IsFiltered J]

def tower (F : J ⥤ A) : ℕ → (J ⥤ A)
  | 0 => F
  | k+1 => tower (next F) k

def arrow (F : J ⥤ A) : colimit (next F) ⟶ colimit (cover F) :=
  colim.map (sequence F).f

def coboundary (F : J ⥤ A) (Y : A) :
    (colimit (cover F) ⟶ Y) →+ (colimit (next F) ⟶ Y) :=
  AddMonoidHom.mk' (fun f => arrow F ≫ f) (fun _ _ => Preadditive.comp_add _ _ _ _ _ _)

/-- Computed using only ordinary Hom, kernels, sums and colimits. -/
abbrev classes (F : J ⥤ A) (Y : A) (n : ℕ) :=
  (colimit (next (tower F n)) ⟶ Y) ⧸ (coboundary (tower F n) Y).range

def first (F : J ⥤ A) (h : ∀ i, FreeOfHigher (F.obj i) Y) :
    Ext.{0} (colimit F) Y 1 ≃+ classes F Y 0 := by
  let s := (exact F).map_of_exact colim
  have := s.epi_g
  have : Mono (arrow F) := s.mono_f
  let e : colimit F ≅ cokernel (arrow F) :=
    s.exact.gIsCokernel.coconePointUniqueUpToIso
      (colimit.isColimit (parallelPair (arrow F) 0))
  refine (extSourceIso Y e 1).trans (sameCokernel
    (delta this Y) (QuotientAddGroup.mk' (coboundary F Y).range)
    (delta_onto this (cover_clean F h 0)) (QuotientAddGroup.mk'_surjective _) ?_)
  intro u
  exact (delta_zero this u).trans (QuotientAddGroup.eq_zero_iff (N := (coboundary F Y).range) u).symm

def compute (F : J ⥤ A) (h : ∀ i, FreeOfHigher (F.obj i) Y) (n : ℕ) :
    Ext.{0} (colimit F) Y (n+1) ≃+ classes F Y n := by
  induction n generalizing F with
  | zero => exact first F h
  | succ n ih => exact (move F h n).symm.trans (ih (next F) (next_clean F h))

def at_union (F : J ⥤ A) (c : Cocone F) (hc : IsColimit c)
    (h : ∀ i, FreeOfHigher (F.obj i) Y) (n : ℕ) :
    Ext.{0} c.pt Y (n+1) ≃+ classes F Y n :=
  let e := hc.coconePointUniqueUpToIso (colimit.isColimit F)
  (extSourceIso Y e _).trans (compute F h n)

end CondensedApex.Cohomology
