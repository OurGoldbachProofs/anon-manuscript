import CondensedZenith.EndObject
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
open CondensedApex.Corona CondensedApex.Division CategoryTheory.Abelian
open CondensedDeepExt.Solid hiding coord assemble assemble_coord
open CondensedFrontier.Internal DetectionAPI
namespace CondensedZenith.Endomorphism
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
attribute [local instance] HasDerivedCategory.standard copies_limits copies_colimits power_add
variable {p : ℕ} {X Y : A}

lemma onto_epi (p : ℕ) : Epi (ontoQ p) := inferInstanceAs (Epi (cokernel.π (embedding p)))
attribute [local instance] onto_epi

def preserves (p : ℕ) : AddSubgroup (series p ⟶ series p) where
  carrier := {f | embedding p ≫ f ≫ ontoQ p = 0}
  add_mem' {f g} hf hg := by
    change embedding p ≫ (f + g) ≫ ontoQ p = 0
    rw [Preadditive.add_comp,Preadditive.comp_add,show embedding p ≫ f ≫ ontoQ p = 0 from hf,
      show embedding p ≫ g ≫ ontoQ p = 0 from hg,add_zero]
  zero_mem' := by change embedding p ≫ (0 : series p ⟶ series p) ≫ ontoQ p = 0; rw [zero_comp,comp_zero]
  neg_mem' {f} hf := by
    change embedding p ≫ (-f) ≫ ontoQ p = 0
    rw [Preadditive.neg_comp,Preadditive.comp_neg,show embedding p ≫ f ≫ ontoQ p = 0 from hf,
      neg_zero]

def act (p : ℕ) : preserves p →+ (corona p ⟶ corona p) :=
  AddMonoidHom.mk' (fun f => cokernel.desc (embedding p) (f.val ≫ ontoQ p) f.property) (by
    intro f g
    apply (cancel_epi (ontoQ p)).mp
    unfold ontoQ
    erw [Preadditive.comp_add,cokernel.π_desc,cokernel.π_desc,cokernel.π_desc]
    exact Preadditive.add_comp _ _ _ _ _ _)

lemma action (f : preserves p) : ontoQ p ≫ act p f = f.val ≫ ontoQ p :=
  cokernel.π_desc _ _ _

theorem every_matrix (hp : 2 ≤ p) : Function.Surjective (act p) := by
  have ha := series_acyclic hp (integral_solid hp) (null_complete (adic_complete hp)) 0
  intro w
  obtain ⟨u,hu⟩ := Ext.covariant_sequence_exact₃ (series p) (short_quotient (embedding_mono hp))
    (Ext.mk₀ (ontoQ p ≫ w)) (zero_add 1) (ha.elim _ _)
  obtain ⟨g,rfl⟩ := (Ext.mk₀_bijective _ _).surjective u
  rw [Ext.mk₀_comp_mk₀] at hu
  have e : g ≫ ontoQ p = ontoQ p ≫ w := (Ext.mk₀_bijective _ _).injective hu
  have z : embedding p ≫ ontoQ p = 0 := cokernel.condition _
  have t : embedding p ≫ g ≫ ontoQ p = 0 := by rw [e,← Category.assoc,z,zero_comp]
  exact ⟨⟨g,t⟩,(cancel_epi (ontoQ p)).mp ((action _).trans e)⟩

theorem kernel_matrix (hp : 2 ≤ p) (f : preserves p) :
    f ∈ (act p).ker ↔ ∃ u : series p ⟶ integral p, u ≫ embedding p = f.val := by
  have := embedding_mono hp
  rw [AddMonoidHom.mem_ker,← cancel_epi (ontoQ p),action,comp_zero]
  constructor
  · intro h
    exact ⟨monoLift _ _ h,monoLift_comp _ _ _⟩
  rintro ⟨u,hu⟩
  rw [← hu,Category.assoc,show embedding p ≫ ontoQ p = 0 from cokernel.condition _,comp_zero]

abbrev matrixQuotient (p : ℕ) := (preserves p) ⧸ (act p).ker

def matrix_end (hp : 2 ≤ p) : matrixQuotient p ≃+ (corona p ⟶ corona p) :=
  QuotientAddGroup.quotientKerEquivOfSurjective (act p) (every_matrix hp)

theorem derived_matrix (hp : 2 ≤ p) :
    SingleHom (corona p) (corona p) 0 (matrixQuotient p) :=
  (pure_zero (matrix_end hp).symm (self_ext hp)).single

end CondensedZenith.Endomorphism
