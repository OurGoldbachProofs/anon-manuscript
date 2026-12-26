import CondensedApex.DualExt
import CondensedApex.Bounded
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
namespace CondensedApex.Field
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
open CondensedDeepExt.Solid hiding coord assemble assemble_coord
open CondensedFrontier.Internal DetectionAPI
attribute [local instance] HasDerivedCategory.standard
local notation "I" => (𝟙_ DSolid)
local notation "P₀" => LiquidNullSequence.Free Point
variable {p : ℕ} {X Y : A}
open CategoryTheory.Abelian CondensedFrontier.Tensor CondensedApex.Corona

/-- A group model for inversion at p, normalized on a fixed lattice. -/
structure Inversion (p : ℕ) (M N : Type*) [AddCommGroup M] [AddCommGroup N] where
  embed : M →+ N
  mono : Function.Injective embed
  clears : ∀ n : N, ∃ i : ℕ, p^i • n ∈ embed.range
  bij : Function.Bijective (fun x : N => p • x)

def unique {M B E : Type*} [AddCommGroup M] [AddCommGroup B] [AddCommGroup E]
    (b : Inversion p M B) (e : Inversion p M E) : B ≃+ E :=
  CondensedDeepExt.invertPrime p b.embed e.embed b.mono e.mono b.clears e.clears b.bij e.bij

def field_form (hp : 2 ≤ p) :
    Inversion p (Points (series p)) (integral p ⟶ LocalField p) := by
  let a := (weights hp).trans (projections P₀ (Adic p)).symm
  let b := AddMonoidHom.mk' (fun f : integral p ⟶ Adic p => f ≫ localFromH p)
    (fun _ _ => Preadditive.add_comp _ _ _ _ _ _)
  have : Mono (localFromH p) := (local_exact_h p).mono_f
  refine ⟨b.comp a.symm.toAddMonoidHom,?_,?_,hom_scale_of_iso _ (local_mul_iso hp)⟩
  · exact fun _ _ h => a.symm.injective ((cancel_mono (localFromH p)).mp h)
  · intro f
    obtain ⟨i,g,hg⟩ := integral_denominator hp f
    refine ⟨i,a g,?_⟩
    change a.symm (a g) ≫ localFromH p = _
    rw [a.symm_apply_apply,hg]

lemma scalar_ext {m : ℕ} (h : IsIso (m • 𝟙 Y)) (X : A) (n : ℕ) :
    Function.Bijective (fun x : Ext.{0} X Y n => m • x) := by
  let e := extTargetIso X (asIso (m • 𝟙 Y)) n
  have he : (fun x : Ext.{0} X Y n => m • x) = e := by
    funext x
    change m • x = x.comp (Ext.mk₀ (m • 𝟙 Y)) (add_zero n)
    have a : Ext.mk₀ (m • 𝟙 Y) = m • Ext.mk₀ (𝟙 Y) := map_nsmul Ext.addEquiv₀.symm m (𝟙 Y)
    rw [a]
    exact (congrArg (m • ·) (Ext.comp_mk₀_id x).symm).trans
      (map_nsmul (x.precomp Y (add_zero n)) m (Ext.mk₀ (𝟙 Y))).symm
  rw [he]
  exact e.bijective

lemma delta_commutes (hp : 2 ≤ p) (v : integral p ⟶ Adic p) :
    induced p 1 (delta (integral_mono hp) (Adic p) v) =
      delta (integral_mono hp) (LocalField p) (v ≫ localFromH p) := by
  let s := short_quotient (integral_mono hp)
  change (s.extClass.comp (Ext.mk₀ v) (add_zero 1)).comp (Ext.mk₀ (localFromH p))
    (add_zero 1) = s.extClass.comp (Ext.mk₀ (v ≫ localFromH p)) (add_zero 1)
  erw [Ext.comp_assoc _ _ _ (add_zero 1) (add_zero 0) (by omega : 1+0+0 = 1),Ext.mk₀_comp_mk₀]

/-- The first cohomology is exactly the p-inversion of the integral corona. -/
def field_corona (hp : 2 ≤ p) :
    Inversion p (Points (corona p)) (Ext.{0} (corona p) (LocalField p) 1) := by
  refine ⟨(induced p 1).comp (corona_ext hp).symm.toAddMonoidHom,
    (injects hp).comp (corona_ext hp).symm.injective,?_,scalar_ext (local_mul_iso hp) _ _⟩
  intro t
  obtain ⟨f,hf⟩ := delta_onto (integral_mono hp) (series_field_high hp 0) t
  obtain ⟨i,g,hg⟩ := integral_denominator hp f
  let x := delta (integral_mono hp) (Adic p) g
  refine ⟨i,corona_ext hp x,?_⟩
  change induced p 1 ((corona_ext hp).symm (corona_ext hp x)) = _
  rw [AddEquiv.symm_apply_apply]
  unfold x
  erw [delta_commutes hp,hg,map_nsmul,hf]

def shift_high (hp : 2 ≤ p) (n : ℕ) :
    Ext.{0} (integral p) (LocalField p) (n+1) ≃+
      Ext.{0} (corona p) (LocalField p) (n+2) := by
  let h := short_quotient (integral_mono hp)
  have e : 1+(n+1) = n+2 := by omega
  refine AddEquiv.ofBijective (h.extClass.precomp (LocalField p) e) ⟨?_,?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨u,hu⟩ := Ext.contravariant_sequence_exact₁ h (LocalField p) x e hx
    rw [← hu,(series_field_high hp n).elim u 0,Ext.comp_zero]
    rfl
  · exact fun x => Ext.contravariant_sequence_exact₃ h (LocalField p) x
      ((series_field_high hp (n+1)).elim _ _) e

end CondensedApex.Field
