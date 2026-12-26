import CondensedZenith.KoszulPoint

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier CondensedApex.Division
open CondensedDeepExt.Solid CondensedFrontier.Internal DetectionAPI
namespace CondensedZenith.Koszul
local notation "A" => LightCondAb
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts HasDerivedCategory.standard
variable {p n d e : ℕ} {X Y : A}

def modMap (p n : ℕ) : block (Adic p) n ⟶ jet p n :=
  diagonalMap n (cokernel.π (mulAdic p))

def modSequence (p n : ℕ) : ShortComplex A :=
  ShortComplex.mk (p • 𝟙 (block (Adic p) n)) (modMap p n) (by
    rw [← diagonal_scale]
    exact diagonal_zero n (cokernel.condition (mulAdic p)))

lemma mod_exact (hp : 2 ≤ p) (n : ℕ) : (modSequence p n).ShortExact := by
  refine ShortComplex.shortExact_of_iso ?_ (diagonal_exact n (short_quotient (adic_mono hp)))
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [modSequence,mulAdic,diagonal_scale]) (by simp [modSequence,modMap])

lemma mod_epi (p n : ℕ) : Epi (modMap p n) := diagonal_epi _ inferInstance

lemma mod_zero (p n : ℕ) : p • modMap p n = 0 := by
  have h : (p • 𝟙 _) ≫ modMap p n = 0 := (modSequence p n).zero
  rwa [Preadditive.nsmul_comp,Category.id_comp] at h

def three (p : ℕ) (x y : X ⟶ X) : (X ⊞ X) ⊞ X ⟶ X :=
  biprod.desc (first x y) (p • 𝟙 X)

lemma three_zero {x y : X ⟶ X} {u : X ⟶ Y} :
    three p x y ≫ u = 0 ↔ (x ≫ u = 0 ∧ y ≫ u = 0) ∧ p • u = 0 := by
  rw [← first_vanish]
  constructor
  · intro h
    constructor
    · simpa only [three,← Category.assoc,biprod.inl_desc,comp_zero] using
        congrArg ((biprod.inl : X ⊞ X ⟶ (X ⊞ X) ⊞ X) ≫ ·) h
    · simpa only [three,← Category.assoc,biprod.inr_desc,Preadditive.nsmul_comp,
        Category.id_comp,comp_zero] using
        congrArg ((biprod.inr : X ⟶ (X ⊞ X) ⊞ X) ≫ ·) h
  rintro ⟨h,k⟩
  apply biprod.hom_ext'
  · rw [← Category.assoc,three,biprod.inl_desc,h,comp_zero]
  rw [← Category.assoc,three,biprod.inr_desc,Preadditive.nsmul_comp,Category.id_comp,k,comp_zero]

variable {x y : X ⟶ X} {q : X ⟶ block (Adic p) n}

lemma mod_annihilate (s : Resolution x y q) : three p x y ≫ q ≫ modMap p n = 0 := by
  rw [three_zero,← first_vanish,← Category.assoc,s.annihilate,zero_comp,
    ← Preadditive.comp_nsmul,mod_zero,comp_zero]
  exact ⟨rfl,rfl⟩

theorem mod_presentation (hp : 2 ≤ p) (s : Resolution x y q) :
    (ShortComplex.mk (three p x y) (q ≫ modMap p n) (mod_annihilate s)).Exact := by
  have : Epi q := s.epi
  have : Epi (modSequence p n).g := (mod_exact hp n).epi_g
  apply exact_of_desc
  intro T u hu
  obtain ⟨h,k⟩ := three_zero.mp hu
  obtain ⟨v,hv⟩ := s.exactAtBase.desc' u (first_vanish.mpr h)
  change q ≫ v = u at hv
  have hq : (p • 𝟙 _) ≫ v = 0 := by
    apply (cancel_epi q).mp
    rw [Preadditive.nsmul_comp,Category.id_comp,Preadditive.comp_nsmul,hv,k,comp_zero]
  obtain ⟨w,hw⟩ := (mod_exact hp n).exact.desc' v hq
  change modMap p n ≫ w = v at hw
  exact ⟨w,by erw [Category.assoc,hw,hv]⟩

def mod_quotient (hp : 2 ≤ p) (s : Resolution x y q) :
    cokernel (three p x y) ≅ jet p n :=
  let _ : Epi q := s.epi
  let _ : Epi (modMap p n) := mod_epi p n
  quotientIso (mod_presentation hp s) inferInstance

/-- The actual cokernel of the three generators, without a shift. -/
abbrev artin (p d e : ℕ) := cokernel (three p (xShift p d) (yShift p e))

def rectangle_jet (hp : 2 ≤ p) (d e : ℕ) : artin p d e ≅ jet p (d*e) :=
  mod_quotient hp (power_resolution hp d e)

def finiteResidues (hp : 2 ≤ p) (n : ℕ) : jet p n ≅ block (disc (ZMod p)) n :=
  biproduct.mapIso (f := layers p n) (g := windows (disc (ZMod p)) n)
    (fun _ => residueIso hp)

def artin_quotient (hp : 2 ≤ p) (d e : ℕ) :
    artin p d e ≅ block (disc (ZMod p)) (d*e) :=
  rectangle_jet hp d e ≪≫ finiteResidues hp _

theorem external_artin (hp : 2 ≤ p) (d e : ℕ) :
    SingleHom (artin p d e) (Adic p) 1 (ULift.{1} (Fin (d*e) → ZMod p)) :=
  (pure_move (extSourceIso (Adic p) (rectangle_jet hp d e))
    (pure_one (jet_hom hp _) (jet_ext hp _) (jet_high hp _))).small

end CondensedZenith.Koszul
