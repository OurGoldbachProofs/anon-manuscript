import CondensedFrontier.Jets
import CondensedApex.Contraction
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
namespace CondensedApex.Division
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
variable {p d : ℕ} {X Y : A}

abbrev windows (X : A) (d : ℕ) : Fin d → A := fun _ => X
abbrev block (X : A) (d : ℕ) := ⨁ windows X d

def prefixMap (X : A) (d : ℕ) : productSpace X ⟶ block X d :=
  biproduct.lift (f := windows X d) (fun i => coord X i.val)

def pad (X : A) (d : ℕ) : block X d ⟶ productSpace X :=
  biproduct.desc (f := windows X d) fun i => single X i.val

lemma pad_prefix (X : A) (d : ℕ) : pad X d ≫ prefixMap X d = 𝟙 _ := by
  apply biproduct.hom_ext'
  intro i
  apply biproduct.hom_ext
  intro j
  rw [Category.comp_id,← Category.assoc,pad,biproduct.ι_desc,Category.assoc,prefixMap,
    biproduct.lift_π,single_coord,biproduct.ι_π]
  by_cases h : i = j
  · subst j
    simp
  · rw [dite_eq_right h,ite_eq_right (fun e => h (Fin.ext e))]

lemma shift_prefix (X : A) (d : ℕ) : shiftIter X d ≫ prefixMap X d = 0 := by
  apply biproduct.hom_ext
  intro i
  rw [Category.assoc,prefixMap,biproduct.lift_π,shiftIter_zero i.isLt,zero_comp]

def quotientShift (X : A) (d : ℕ) : cokernel (shiftIter X d) ≅ block X d where
  hom := cokernel.desc _ _ (shift_prefix X d)
  inv := pad X d ≫ cokernel.π _
  hom_inv_id := by
    apply (cancel_epi (cokernel.π (shiftIter X d))).mp
    rw [← Category.assoc,cokernel.π_desc,Category.comp_id]
    apply sub_eq_zero.mp
    apply truncated_zero (k := d)
    · rw [Preadditive.comp_sub,← Category.assoc,shift_prefix,zero_comp,cokernel.condition,sub_zero]
    intro i hi
    let j : Fin d := ⟨i,hi⟩
    have h : biproduct.ι (windows X d) j ≫ pad X d = single X i := biproduct.ι_desc _ _
    rw [← h,Preadditive.comp_sub,Category.assoc,Category.assoc,← Category.assoc (pad X d),
      pad_prefix,Category.id_comp,sub_self]
  inv_hom_id := by rw [Category.assoc,cokernel.π_desc,pad_prefix]

def drop (X : A) : ℕ → (productSpace X ⟶ productSpace X)
  | 0 => 𝟙 _
  | d+1 => shiftLeft X ≫ drop X d

lemma shift_drop (X : A) (d : ℕ) : shiftIter X d ≫ drop X d = 𝟙 _ := by
  induction d with
  | zero => rw [shiftIter,drop,Category.id_comp]
  | succ d ih =>
    rw [shiftIter,drop,Category.assoc,← Category.assoc (shiftRight X),shift_split,
      Category.id_comp,ih]

/-- Multiplication by a polynomial of degree less than d acts coefficientwise
before the corresponding shifts. The coefficients may be arbitrary endomorphisms. -/
def lowerTerms (g : Fin d → (X ⟶ X)) : productSpace X ⟶ productSpace X :=
  ∑ i, powerFunctor.map (g i) ≫ shiftIter X i.val

def distinguished (g : Fin d → (Adic p ⟶ Adic p)) : series p ⟶ series p :=
  shiftIter (Adic p) d + p • lowerTerms g

def correction (g : Fin d → (Adic p ⟶ Adic p)) : series p ⟶ series p :=
  𝟙 _ + p • (drop (Adic p) d ≫ lowerTerms g)

theorem factor (g : Fin d → (Adic p ⟶ Adic p)) :
    distinguished g = shiftIter (Adic p) d ≫ correction g := by
  rw [distinguished,correction,Preadditive.comp_add,Category.comp_id,
    Preadditive.comp_nsmul,← Category.assoc,shift_drop,Category.id_comp]

theorem regular (hp : 2 ≤ p) (g : Fin d → (Adic p ⟶ Adic p)) :
    Mono (distinguished g) := by
  have : IsIso (correction g) := series_unit hp _
  have : Mono (shiftIter (Adic p) d) := mono_of_mono_fac (shift_drop _ _)
  rw [factor]
  infer_instance

def division (hp : 2 ≤ p) (g : Fin d → (Adic p ⟶ Adic p)) :
    cokernel (distinguished g) ≅ block (Adic p) d := by
  have : IsIso (correction g) := series_unit hp _
  rw [factor]
  exact cokernelCompIsIso _ _ ≪≫ quotientShift _ _

theorem exact_division (hp : 2 ≤ p) (g : Fin d → (Adic p ⟶ Adic p)) :
    (ShortComplex.mk (distinguished g) (cokernel.π _ ≫ (division hp g).hom)
      (by rw [← Category.assoc,cokernel.condition,zero_comp])).ShortExact := by
  have h := short_quotient (regular hp g)
  refine ShortComplex.shortExact_of_iso ?_ h
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (division hp g)
    (by simp) (by simp)

theorem residue_ideal (g : Fin d → (Adic p ⟶ Adic p)) (f : series p ⟶ Y)
    (h : p • f = 0) :
    distinguished g ≫ f = 0 ↔ shiftIter (Adic p) d ≫ f = 0 := by
  rw [distinguished,Preadditive.add_comp,Preadditive.nsmul_comp,
    ← Preadditive.comp_nsmul,h,comp_zero,add_zero]

theorem residue_division (g : Fin d → (Adic p ⟶ Adic p)) :
    Epi (jetMap p d) ∧ p • jetMap p d = 0 ∧ distinguished g ≫ jetMap p d = 0 ∧
    ∀ (Y : A) (f : series p ⟶ Y), p • f = 0 → distinguished g ≫ f = 0 →
      ∃! u : jet p d ⟶ Y, jetMap p d ≫ u = f :=
  ⟨jet_epi p d,(jet_relations p d).1,
    (residue_ideal g _ (jet_relations p d).1).mpr (jet_relations p d).2,
    fun _ f h k => jet_desc f h ((residue_ideal g f h).mp k)⟩

theorem residue_dual (hp : 2 ≤ p) (g : Fin d → (Adic p ⟶ Adic p)) :
    distinguished g ≫ jetMap p d = 0 ∧
    SingleHom (jet p d) (Adic p) 1 (ULift.{1} (Fin d → ZMod p)) :=
  ⟨(residue_division g).2.2.1,jet_derived hp d⟩

end CondensedApex.Division
