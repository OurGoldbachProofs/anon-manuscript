import Mathlib.CategoryTheory.Triangulated.Orthogonal
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Cone-Orthogonal Triangulated Localization Engine (`DerivedCondensed.Basic.ConeOrthogonal`)

Given any family of morphisms `f : ∀ i : ι, A i ⟶ B i` in a pretriangulated category `T`, we
define the derived-local object property:
```
derivedMorphismLocalProperty f K  :=  ∀ i (n : ℤ), Function.Bijective (fun g : B i ⟶ K⟦n⟧ => f i ≫ g)
```
We prove:
1. `derivedMorphismLocalProperty f = (coneShiftProperty f).rightOrthogonal`, where
   `coneShiftProperty f` is the shift-closed class of mapping cones of `f i`.
2. By Mathlib's `ObjectProperty.rightOrthogonal.isTriangulated`, **`derivedMorphismLocalProperty f`
   is ALWAYS a triangulated subcategory (`IsTriangulated`) of `T`**!
3. When `T = DerivedCategory C` for an abelian category `C` and the test family is lifted from
   degree-0 morphisms `f : ∀ i : ι, A i ⟶ B i` in `C`:
   - `isDerivedMorphismLocal_single_iff_ext`: a degree-0 object `M[0]` is derived-local iff
     precomposition with `f i` induces a bijection `Ext^m(B i, M) → Ext^m(A i, M)` for ALL `i`
     and ALL `m : ℕ` (negative degrees vanish automatically by the standard t-structure!).
   - `isDerivedMorphismLocal_single_zero`: degree-0 derived locality implies abelian locality
     (`f i ≫ -` bijective on `Hom_C(B i, M) → Hom_C(A i, M)`).
   - `isDerivedMorphismLocal_single_shortExact_two_of_three`: full 2-out-of-3 on short exact
     sequences in `C`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace DerivedCondensed

open CategoryTheory Limits Pretriangulated Abelian

section GeneralPretriangulated

variable {T : Type*} [Category* T] [HasZeroObject T] [HasShift T ℤ] [Preadditive T]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

/-- An object `K : T` is **derived-local** with respect to a family of morphisms
`f : ∀ i : ι, A i ⟶ B i` if precomposition with `f i` induces a bijection
`(B i ⟶ K⟦n⟧) → (A i ⟶ K⟦n⟧)` for every index `i` and every shift `n : ℤ`. -/
def derivedMorphismLocalProperty {ι : Type*} {A B : ι → T} (f : ∀ i : ι, A i ⟶ B i) :
    ObjectProperty T :=
  fun K => ∀ (i : ι) (n : ℤ), Function.Bijective (fun g : B i ⟶ K⟦n⟧ => f i ≫ g)

/-- The shift-closed class of mapping cones of a family of morphisms `f : ∀ i : ι, A i ⟶ B i`. -/
def coneShiftProperty {ι : Type*} {A B : ι → T} (f : ∀ i : ι, A i ⟶ B i) :
    ObjectProperty T :=
  fun Z => ∃ (i : ι) (n : ℤ) (C : T) (g : B i ⟶ C) (h : C ⟶ (A i)⟦(1 : ℤ)⟧),
    Triangle.mk (f i) g h ∈ distTriang T ∧ Nonempty (Z ≅ C⟦n⟧)

instance coneShiftProperty_isStableUnderShift {ι : Type*} {A B : ι → T}
    (f : ∀ i : ι, A i ⟶ B i) : (coneShiftProperty f).IsStableUnderShift ℤ where
  isStableUnderShiftBy m :=
    { le_shift := by
        rintro Z ⟨i, n, C, g, h, hT, ⟨e⟩⟩
        refine ⟨i, n + m, C, g, h, hT, ⟨?_⟩⟩
        exact (shiftFunctor T m).mapIso e ≪≫ (shiftFunctorAdd' T n m (n + m) rfl).symm.app C }

/-- Canonical shift isomorphism `X ≅ (X⟦m⟧)⟦-m⟧`. -/
private noncomputable def selfIsoShiftNegShift (X : T) (m : ℤ) : X ≅ (X⟦m⟧)⟦-m⟧ :=
  (shiftFunctorZero T ℤ).symm.app X ≪≫ (shiftFunctorAdd' T m (-m) 0 (by omega)).app X

omit [HasZeroObject T] [Pretriangulated T] in
/-- Exact equivalence between `Hom(C, K⟦n⟧) = 0` for all `n : ℤ` and `Hom(C⟦m⟧, K) = 0` for all
`m : ℤ`. -/
private lemma hom_shift_right_eq_zero_iff {C K : T} :
    (∀ n : ℤ, ∀ β : C ⟶ K⟦n⟧, β = 0) ↔ (∀ m : ℤ, ∀ α : C⟦m⟧ ⟶ K, α = 0) := by
  constructor
  · intro h m α
    have h0 : (selfIsoShiftNegShift C m).hom ≫ α⟦-m⟧' = 0 := h (-m) _
    have h1 : α⟦-m⟧' = 0 := (cancel_epi (selfIsoShiftNegShift C m).hom).mp (by simpa using h0)
    exact (shiftFunctor T (-m)).map_injective (by simpa using h1)
  · intro h n β
    have h0 : β⟦-n⟧' ≫ (selfIsoShiftNegShift K n).inv = 0 := h (-n) _
    have h1 : β⟦-n⟧' = 0 := (cancel_mono (selfIsoShiftNegShift K n).inv).mp (by simpa using h0)
    exact (shiftFunctor T (-n)).map_injective (by simpa using h1)

/-- Key triangulated equivalence: an object `K` is derived-local for a morphism family `f` if and
only if `K` belongs to `(coneShiftProperty f).rightOrthogonal`. -/
theorem derivedMorphismLocalProperty_eq_rightOrthogonal {ι : Type*} {A B : ι → T}
    (f : ∀ i : ι, A i ⟶ B i) :
    derivedMorphismLocalProperty f = (coneShiftProperty f).rightOrthogonal := by
  ext K
  constructor
  · intro hK Z β hZ
    rcases hZ with ⟨i, m, C, g, h, hT, ⟨e⟩⟩
    have hC0 : ∀ n : ℤ, ∀ γ : C ⟶ K⟦n⟧, γ = 0 := by
      intro n γ
      have hfg : f i ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
      have hzero : f i ≫ (g ≫ γ) = 0 := by
        rw [← Category.assoc, hfg, Limits.zero_comp]
      have hgγ : g ≫ γ = 0 := (hK i n).1 (by simpa using hzero)
      have hrot : (Triangle.mk (f i) g h).rotate ∈ distTriang T := rot_of_distTriang _ hT
      obtain ⟨δ, hδ⟩ := Triangle.yoneda_exact₂ _ hrot γ hgγ
      have hδ_lift : ∃ ε : (B i)⟦(1 : ℤ)⟧ ⟶ K⟦n⟧, (f i)⟦(1 : ℤ)⟧' ≫ ε = δ := by
        let eA : A i ≅ ((A i)⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧ := selfIsoShiftNegShift (A i) 1
        let eB : B i ≅ ((B i)⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧ := selfIsoShiftNegShift (B i) 1
        let eK : (K⟦n⟧)⟦(-1 : ℤ)⟧ ≅ K⟦n - 1⟧ :=
          (shiftFunctorAdd' T n (-1 : ℤ) (n - 1) (by omega)).symm.app K
        let u : A i ⟶ K⟦n - 1⟧ := eA.hom ≫ δ⟦(-1 : ℤ)⟧' ≫ eK.hom
        obtain ⟨v, hv⟩ := (hK i (n - 1)).2 u
        dsimp only at hv
        let ε0 : ((B i)⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧ ⟶ (K⟦n⟧)⟦(-1 : ℤ)⟧ := eB.inv ≫ v ≫ eK.inv
        let ε : (B i)⟦(1 : ℤ)⟧ ⟶ K⟦n⟧ := (shiftFunctor T (-1 : ℤ)).preimage ε0
        refine ⟨ε, ?_⟩
        apply (shiftFunctor T (-1 : ℤ)).map_injective
        rw [Functor.map_comp, Functor.map_preimage]
        have hnat : f i ≫ eB.hom = eA.hom ≫ ((f i)⟦(1 : ℤ)⟧')⟦(-1 : ℤ)⟧' := by
          have h1 := ((shiftFunctorZero T ℤ).symm ≪≫
            shiftFunctorAdd' T 1 (-1 : ℤ) 0 (by omega)).hom.naturality (f i)
          simpa [eA, eB, selfIsoShiftNegShift, Category.assoc] using h1
        have hnat' : eA.hom ≫ ((f i)⟦(1 : ℤ)⟧')⟦(-1 : ℤ)⟧' ≫ eB.inv = f i := by
          rw [← Category.assoc, ← hnat, Category.assoc, eB.hom_inv_id, Category.comp_id]
        apply (cancel_epi eA.hom).mp
        calc eA.hom ≫ ((f i)⟦(1 : ℤ)⟧')⟦(-1 : ℤ)⟧' ≫ ε0
            = (eA.hom ≫ ((f i)⟦(1 : ℤ)⟧')⟦(-1 : ℤ)⟧' ≫ eB.inv) ≫ v ≫ eK.inv := by
              simp only [ε0, Category.assoc]
          _ = f i ≫ v ≫ eK.inv := by rw [hnat']
          _ = (f i ≫ v) ≫ eK.inv := by rw [Category.assoc]
          _ = u ≫ eK.inv := by rw [hv]
          _ = eA.hom ≫ δ⟦(-1 : ℤ)⟧' := by
              simp only [u, Category.assoc, eK.hom_inv_id, Category.comp_id]
      obtain ⟨ε, hε⟩ := hδ_lift
      have hcomp0 : h ≫ (-(f i)⟦(1 : ℤ)⟧') = 0 := comp_distTriang_mor_zero₂₃ _ hrot
      have hcomp0' : h ≫ (f i)⟦(1 : ℤ)⟧' = 0 := by
        simpa [Preadditive.comp_neg, neg_eq_zero] using hcomp0
      change γ = h ≫ δ at hδ
      rw [hδ, ← hε, ← Category.assoc, hcomp0', Limits.zero_comp]
    have hCm : ∀ α : C⟦m⟧ ⟶ K, α = 0 := fun α => (hom_shift_right_eq_zero_iff.mp hC0) m α
    have heβ : e.inv ≫ β = 0 := hCm (e.inv ≫ β)
    have hβ : β = e.hom ≫ (e.inv ≫ β) := by rw [← Category.assoc, e.hom_inv_id, Category.id_comp]
    rw [hβ, heβ, Limits.comp_zero]
  · intro hK i n
    obtain ⟨C, g, h, hT⟩ := distinguished_cocone_triangle (f i)
    have hC0 : ∀ k : ℤ, ∀ γ : C ⟶ K⟦k⟧, γ = 0 := by
      apply hom_shift_right_eq_zero_iff.mpr
      intro m α
      exact hK α ⟨i, m, C, g, h, hT, ⟨Iso.refl _⟩⟩
    constructor
    · intro α₁ α₂ hEq
      dsimp only at hEq
      suffices hdiff : α₁ - α₂ = 0 from sub_eq_zero.mp hdiff
      have h0 : f i ≫ (α₁ - α₂) = 0 := by
        rw [Preadditive.comp_sub, hEq, sub_self]
      obtain ⟨β, hβ⟩ := Triangle.yoneda_exact₂ _ hT (α₁ - α₂) h0
      rw [hβ, hC0 n β, Limits.comp_zero]
    · intro γ
      have hinv := inv_rot_of_distTriang _ hT
      have hzero : (Triangle.mk (f i) g h).invRotate.mor₁ ≫ γ = 0 := by
        have hC' : ∀ α : C⟦(-1 : ℤ)⟧ ⟶ K⟦n⟧, α = 0 := by
          intro α
          let eC : C ≅ (C⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧ :=
            (shiftFunctorZero T ℤ).symm.app C ≪≫ (shiftFunctorAdd' T (-1 : ℤ) (1 : ℤ) 0 (by omega)).app C
          let eK : (K⟦n⟧)⟦(1 : ℤ)⟧ ≅ K⟦n + 1⟧ :=
            (shiftFunctorAdd' T n (1 : ℤ) (n + 1) rfl).symm.app K
          have hu : eC.hom ≫ α⟦(1 : ℤ)⟧' ≫ eK.hom = 0 := hC0 (n + 1) _
          have hu1 : α⟦(1 : ℤ)⟧' ≫ eK.hom = 0 := (cancel_epi eC.hom).mp (by simpa using hu)
          have hu2 : α⟦(1 : ℤ)⟧' = 0 := (cancel_mono eK.hom).mp (by simpa using hu1)
          exact (shiftFunctor T (1 : ℤ)).map_injective (by simpa using hu2)
        exact hC' _
      obtain ⟨β, hβ⟩ := Triangle.yoneda_exact₂ _ hinv γ hzero
      exact ⟨β, hβ.symm⟩

/-- Every cone-orthogonal derived-local subcategory `derivedMorphismLocalProperty f` is closed
under isomorphisms. -/
instance derivedMorphismLocalProperty_isClosedUnderIsomorphisms {ι : Type*} {A B : ι → T}
    (f : ∀ i : ι, A i ⟶ B i) :
    (derivedMorphismLocalProperty f).IsClosedUnderIsomorphisms := by
  rw [derivedMorphismLocalProperty_eq_rightOrthogonal]
  infer_instance

/-- Every cone-orthogonal derived-local subcategory `derivedMorphismLocalProperty f` is a
**triangulated subcategory** of `T`! -/
instance derivedMorphismLocalProperty_isTriangulated {ι : Type*} {A B : ι → T}
    (f : ∀ i : ι, A i ⟶ B i) :
    (derivedMorphismLocalProperty f).IsTriangulated := by
  rw [derivedMorphismLocalProperty_eq_rightOrthogonal]
  infer_instance

end GeneralPretriangulated

section AbelianDegreeZeroBridge

universe w

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- Single-degree `Ext` characterization of derived locality: for any family of morphisms
`f : ∀ i : ι, A i ⟶ B i` in an abelian category `C`, an object `M[0]` in `DerivedCategory C` is
derived-local for `f[0]` if and only if precomposition with `f i` induces a bijection
`Ext^m(B i, M) → Ext^m(A i, M)` for EVERY `i : ι` and EVERY `m : ℕ`! -/
theorem isDerivedMorphismLocal_single_iff_ext [HasExt.{w} C]
    {ι : Type*} {A B : ι → C} (f : ∀ i : ι, A i ⟶ B i) (M : C) :
    derivedMorphismLocalProperty (fun i => (DerivedCategory.singleFunctor C 0).map (f i))
        ((DerivedCategory.singleFunctor C 0).obj M) ↔
      ∀ (i : ι) (m : ℕ),
        Function.Bijective (fun e : Ext.{w} (B i) M m => (Ext.mk₀ (f i)).comp e (zero_add m)) := by
  constructor
  · intro h i m
    let eB := Ext.homEquiv (X := B i) (Y := M) (n := m)
    let eA := Ext.homEquiv (X := A i) (Y := M) (n := m)
    have hcomm :
        (fun g : (DerivedCategory.singleFunctor C 0).obj (B i) ⟶
            ((DerivedCategory.singleFunctor C 0).obj M)⟦(m : ℤ)⟧ =>
          (DerivedCategory.singleFunctor C 0).map (f i) ≫ g) ∘ eB =
        eA ∘ (fun e : Ext.{w} (B i) M m => (Ext.mk₀ (f i)).comp e (zero_add m)) := by
      ext e
      dsimp only [Function.comp_apply, eB, eA]
      change (DerivedCategory.singleFunctor C 0).map (f i) ≫ e.hom =
        ((Ext.mk₀ (f i)).comp e (zero_add m)).hom
      rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp]
    have hcomp : Function.Bijective
        (eA ∘ (fun e : Ext.{w} (B i) M m => (Ext.mk₀ (f i)).comp e (zero_add m))) := by
      rw [← hcomm]
      exact (h i (m : ℤ)).comp eB.bijective
    exact (Function.Bijective.of_comp_iff' eA.bijective _).mp hcomp
  · intro h i n
    by_cases hn : 0 ≤ n
    · lift n to ℕ using hn
      let eB := Ext.homEquiv (X := B i) (Y := M) (n := n)
      let eA := Ext.homEquiv (X := A i) (Y := M) (n := n)
      have hcomm :
          (fun g : (DerivedCategory.singleFunctor C 0).obj (B i) ⟶
              ((DerivedCategory.singleFunctor C 0).obj M)⟦(n : ℤ)⟧ =>
            (DerivedCategory.singleFunctor C 0).map (f i) ≫ g) ∘ eB =
          eA ∘ (fun e : Ext.{w} (B i) M n => (Ext.mk₀ (f i)).comp e (zero_add n)) := by
        ext e
        dsimp only [Function.comp_apply, eB, eA]
        change (DerivedCategory.singleFunctor C 0).map (f i) ≫ e.hom =
          ((Ext.mk₀ (f i)).comp e (zero_add n)).hom
        rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp]
      have hcomp : Function.Bijective
          ((fun g : (DerivedCategory.singleFunctor C 0).obj (B i) ⟶
              ((DerivedCategory.singleFunctor C 0).obj M)⟦(n : ℤ)⟧ =>
            (DerivedCategory.singleFunctor C 0).map (f i) ≫ g) ∘ eB) := by
        rw [hcomm]
        exact eA.bijective.comp (h i n)
      exact (Function.Bijective.of_comp_iff _ eB.bijective).mp hcomp
    · let t := DerivedCategory.TStructure.t (C := C)
      have hge_neg : t.ge (-n) (((DerivedCategory.singleFunctor C 0).obj M)⟦n⟧) :=
        t.ge_shift 0 n (-n) (by omega) _
          (inferInstance : ((DerivedCategory.singleFunctor C 0).obj M).IsGE 0).ge
      have hge1 : t.ge 1 (((DerivedCategory.singleFunctor C 0).obj M)⟦n⟧) :=
        t.ge_antitone (by omega : (1 : ℤ) ≤ -n) _ hge_neg
      have hleB : t.le 0 ((DerivedCategory.singleFunctor C 0).obj (B i)) :=
        (inferInstance : ((DerivedCategory.singleFunctor C 0).obj (B i)).IsLE 0).le
      have hleA : t.le 0 ((DerivedCategory.singleFunctor C 0).obj (A i)) :=
        (inferInstance : ((DerivedCategory.singleFunctor C 0).obj (A i)).IsLE 0).le
      have hB0 : ∀ g : (DerivedCategory.singleFunctor C 0).obj (B i) ⟶
          ((DerivedCategory.singleFunctor C 0).obj M)⟦n⟧, g = 0 := fun g =>
        t.zero' g hleB hge1
      have hA0 : ∀ g : (DerivedCategory.singleFunctor C 0).obj (A i) ⟶
          ((DerivedCategory.singleFunctor C 0).obj M)⟦n⟧, g = 0 := fun g =>
        t.zero' g hleA hge1
      exact ⟨fun g₁ g₂ _ => by rw [hB0 g₁, hB0 g₂],
        fun u => ⟨0, by dsimp only; rw [hA0 u, Limits.comp_zero]⟩⟩

/-- Degree-0 derived locality implies abelian locality (`f i ≫ -` bijective on `Hom_C`). -/
theorem isDerivedMorphismLocal_single_zero
    {ι : Type*} {A B : ι → C} (f : ∀ i : ι, A i ⟶ B i) (M : C)
    (h : derivedMorphismLocalProperty (fun i => (DerivedCategory.singleFunctor C 0).map (f i))
        ((DerivedCategory.singleFunctor C 0).obj M)) (i : ι) :
    Function.Bijective (fun g : B i ⟶ M => f i ≫ g) := by
  have h0 := h i 0
  have hff : (DerivedCategory.singleFunctor C 0).FullyFaithful :=
    Functor.FullyFaithful.ofFullyFaithful _
  let eB : (B i ⟶ M) ≃ ((DerivedCategory.singleFunctor C 0).obj (B i) ⟶
      ((DerivedCategory.singleFunctor C 0).obj M)⟦(0 : ℤ)⟧) :=
    hff.homEquiv.trans (ShiftedHom.homEquiv 0 rfl)
  let eA : (A i ⟶ M) ≃ ((DerivedCategory.singleFunctor C 0).obj (A i) ⟶
      ((DerivedCategory.singleFunctor C 0).obj M)⟦(0 : ℤ)⟧) :=
    hff.homEquiv.trans (ShiftedHom.homEquiv 0 rfl)
  have hcomm :
      (fun g => (DerivedCategory.singleFunctor C 0).map (f i) ≫ g) ∘ eB =
        eA ∘ (fun g : B i ⟶ M => f i ≫ g) := by
    ext g
    simp [eB, eA, ShiftedHom.mk₀, Category.assoc]
  have hcomp : Function.Bijective (eA ∘ (fun g : B i ⟶ M => f i ≫ g)) := by
    rw [← hcomm]
    exact h0.comp eB.bijective
  exact (Function.Bijective.of_comp_iff' eA.bijective _).mp hcomp

/-- Short exact 2-out-of-3 closure for degree-0 derived-local objects in any abelian category `C`. -/
theorem isDerivedMorphismLocal_single_shortExact_two_of_three
    {ι : Type*} {A B : ι → C} (f : ∀ i : ι, A i ⟶ B i)
    (S : ShortComplex C) (hS : S.ShortExact) :
    let P := derivedMorphismLocalProperty (fun i => (DerivedCategory.singleFunctor C 0).map (f i))
    (P ((DerivedCategory.singleFunctor C 0).obj S.X₁) →
      P ((DerivedCategory.singleFunctor C 0).obj S.X₃) →
      P ((DerivedCategory.singleFunctor C 0).obj S.X₂)) ∧
    (P ((DerivedCategory.singleFunctor C 0).obj S.X₁) →
      P ((DerivedCategory.singleFunctor C 0).obj S.X₂) →
      P ((DerivedCategory.singleFunctor C 0).obj S.X₃)) ∧
    (P ((DerivedCategory.singleFunctor C 0).obj S.X₂) →
      P ((DerivedCategory.singleFunctor C 0).obj S.X₃) →
      P ((DerivedCategory.singleFunctor C 0).obj S.X₁)) := by
  dsimp only
  have hdist := hS.singleTriangle_distinguished
  refine ⟨fun h1 h3 => ?_, fun h1 h2 => ?_, fun h2 h3 => ?_⟩
  · obtain ⟨Y, hY, ⟨e⟩⟩ := (derivedMorphismLocalProperty _).ext_of_isTriangulatedClosed₂' _ hdist h1 h3
    exact (derivedMorphismLocalProperty _).prop_of_iso e.symm hY
  · obtain ⟨Y, hY, ⟨e⟩⟩ := (derivedMorphismLocalProperty _).ext_of_isTriangulatedClosed₃' _ hdist h1 h2
    exact (derivedMorphismLocalProperty _).prop_of_iso e.symm hY
  · obtain ⟨Y, hY, ⟨e⟩⟩ := (derivedMorphismLocalProperty _).ext_of_isTriangulatedClosed₁' _ hdist h2 h3
    exact (derivedMorphismLocalProperty _).prop_of_iso e.symm hY

end AbelianDegreeZeroBridge

end DerivedCondensed
