import CondensedFrontier.Dual

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.MonoidalCategory
open LiquidNullSequence DerivedCondensed.Light CondensedAnalytic.LiquidTheory
open CondensedDeep CondensedDeepExt
namespace CondensedFrontier
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
local notation "Fr" => LiquidNullSequence.Free

variable {X Y M : A} {f : X ⟶ Y}

lemma short_quotient (hf : Mono f) :
    (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact where
  exact := ShortComplex.exact_cokernel _

def delta (hf : Mono f) (M : A) : (X ⟶ M) →+ Ext.{0} (cokernel f) M 1 :=
  ((short_quotient hf).extClass.precomp M (add_zero 1)).comp Ext.addEquiv₀.symm.toAddMonoidHom

lemma delta_onto (hf : Mono f) (h : Subsingleton (Ext.{0} Y M 1)) :
    Function.Surjective (delta hf M) := by
  intro v
  obtain ⟨u,hu⟩ := Ext.contravariant_sequence_exact₃ (short_quotient hf) M v
    (h.elim _ _) (add_zero 1)
  obtain ⟨g,rfl⟩ := (Ext.mk₀_bijective _ _).surjective u
  exact ⟨g,hu⟩

lemma delta_zero (hf : Mono f) (v : X ⟶ M) :
    delta hf M v = 0 ↔ ∃ u, f ≫ u = v := by
  change (short_quotient hf).extClass.comp (Ext.mk₀ v) (add_zero 1) = 0 ↔ _
  constructor
  · intro h
    obtain ⟨u,hu⟩ := Ext.contravariant_sequence_exact₁ (short_quotient hf) M
      (Ext.mk₀ v) (add_zero 1) h
    obtain ⟨g,rfl⟩ := (Ext.mk₀_bijective _ _).surjective u
    rw [Ext.mk₀_comp_mk₀] at hu
    exact ⟨g,(Ext.mk₀_bijective _ _).injective hu⟩
  · rintro ⟨g,rfl⟩
    rw [← Ext.mk₀_comp_mk₀]
    exact (short_quotient hf).extClass_comp_assoc (Ext.mk₀ g)

lemma quotient_high (hf : Mono f) (n : ℕ) (hx : Subsingleton (Ext.{0} X M (n+1)))
    (hy : Subsingleton (Ext.{0} Y M (n+2))) :
    Subsingleton (Ext.{0} (cokernel f) M (n+2)) := by
  suffices h : ∀ u : Ext.{0} (cokernel f) M (n+2), u = 0 from
    ⟨fun a b => (h a).trans (h b).symm⟩
  intro v
  obtain ⟨u,hu⟩ := Ext.contravariant_sequence_exact₃ (short_quotient hf) M v
    (hy.elim _ _) (show 1 + (n+1) = n+2 by omega)
  rw [← hu,hx.elim u 0,Ext.comp_zero]

lemma quotient_hom (f : X ⟶ Y) (h : ∀ v : Y ⟶ M, f ≫ v = 0 → v = 0) :
    Subsingleton (cokernel f ⟶ M) := by
  have hz (a : cokernel f ⟶ M) : cokernel.π f ≫ a = 0 :=
    h _ (by rw [← Category.assoc,cokernel.condition,zero_comp])
  exact ⟨fun a b => (cancel_epi (cokernel.π f)).mp ((hz a).trans (hz b).symm)⟩

end CondensedFrontier
