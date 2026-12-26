import CondensedApex.FactorialBound
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
namespace CondensedApex.Adelic
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
open CategoryTheory.Abelian
open CondensedDeepExt.Solid hiding coord assemble assemble_coord
open CondensedFrontier.Internal DetectionAPI
attribute [local instance] HasDerivedCategory.standard copies_limits copies_colimits power_add
local notation "U" => D₀ ProdZ
local notation "H" => ProfiniteIntegers
variable {X Y : A} {w : ℕ → ℕ}
open CondensedFrontier.Tensor CondensedApex.Corona
local notation "R" => D₀ (disc ℚ)

variable {S : ShortComplex A} {G : Type} [AddCommGroup G]

def boundedSequence (G : Type) [AddCommGroup G] : AddSubgroup (ℕ → G) where
  carrier := {x | ∃ d : ℕ, d ≠ 0 ∧ d • x = 0}
  zero_mem' := ⟨1,by decide,smul_zero 1⟩
  add_mem' := by
    rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
    refine ⟨a*b,mul_ne_zero ha hb,?_⟩
    rw [smul_add,mul_smul _ _ y,hy,smul_zero,mul_comm,mul_smul,hx,smul_zero,add_zero]
  neg_mem' := by
    rintro x ⟨a,ha,hx⟩
    exact ⟨a,ha,by rw [smul_neg,hx,neg_zero]⟩

def read (G : Type) [AddCommGroup G] : (cZero Z ⟶ disc G) ≃+ (ℕ → G) :=
  let a : (cZero Z ⟶ disc G) ≃+ (integerSum ⟶ disc G) :=
    { toFun := fun f => finiteUnit.hom ≫ f
      invFun := fun f => finiteUnit.inv ≫ f
      left_inv := fun f => finiteUnit.inv_hom_id_assoc f
      right_inv := fun f => finiteUnit.hom_inv_id_assoc f
      map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _ }
  (a.trans (telescopeCoordinates _)).trans (AddEquiv.piCongrRight fun _ => pointDiscrete G)

lemma extend_torsion (h : S.ShortExact) (a : S.X₁ ⟶ Y) {d : ℕ} (hd : d • a = 0)
    (hs : IsIso (d • 𝟙 S.X₃)) : ∃ b, S.f ≫ b = a := by
  let u := h.extClass.precomp Y (add_zero 1)
  have z : u (Ext.mk₀ a) = 0 := by
    apply (ext_scalar_of_iso hs Y 1).injective
    change d • u (Ext.mk₀ a) = d • (0 : Ext.{0} S.X₃ Y 1)
    rw [smul_zero,← map_nsmul,show d • Ext.mk₀ a = Ext.mk₀ (d • a) from
      (map_nsmul Ext.addEquiv₀.symm d a).symm,hd,Ext.mk₀_zero,map_zero]
  obtain ⟨v,hv⟩ := Ext.contravariant_sequence_exact₁ h Y (Ext.mk₀ a) (add_zero 1) z
  obtain ⟨b,rfl⟩ := (Ext.mk₀_bijective _ _).surjective v
  rw [Ext.mk₀_comp_mk₀] at hv
  exact ⟨b,(Ext.mk₀_bijective _ _).injective hv⟩

lemma unique_torsion (h : S.ShortExact) (a : S.X₂ ⟶ Y) (ha : S.f ≫ a = 0)
    {d : ℕ} (hd : d • a = 0) (hs : IsIso (d • 𝟙 S.X₃)) : a = 0 := by
  have := h.epi_g
  let b := h.exact.desc a ha
  have hb : S.g ≫ b = a := h.exact.g_desc _ ha
  have hz : b = 0 := by
    apply (cancel_epi (d • 𝟙 S.X₃)).mp
    apply (cancel_epi S.g).mp
    rw [Preadditive.nsmul_comp,Category.id_comp,Preadditive.comp_nsmul,
      hb,hd,comp_zero,comp_zero]
  rw [← hb,hz,comp_zero]

def character (G : Type) [AddCommGroup G] : (integers ⟶ disc G) →+ (ℕ → G) :=
  AddMonoidHom.mk' (fun f => read G (Null.map (diagonal factorialBase) ≫ f)) (by
    intro a b
    rw [Preadditive.comp_add,map_add])

def characters (G : Type) [AddCommGroup G] :
    (integers ⟶ disc G) ≃+ boundedSequence G := by
  have h := (diagonal_sequence factorial_lower).map_of_exact Null
  have hu (d : ℕ) (hd : d ≠ 0) := functor_scalar Null _ (quotient_mul_iso d hd)
  have bound (f : integers ⟶ disc G) : character G f ∈ boundedSequence G := by
    obtain ⟨d,hd,hf⟩ := bounded_map (null_all_orders all_orders) f
    exact ⟨d,hd,by rw [← map_nsmul,hf,map_zero]⟩
  refine AddEquiv.ofBijective ((character G).codRestrict (boundedSequence G) bound) ⟨?_,?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    obtain ⟨d,hd,hf'⟩ := bounded_map (null_all_orders all_orders) f
    apply unique_torsion h f _ hf' (hu d hd)
    apply (read G).injective
    rw [map_zero]
    exact congrArg Subtype.val hf
  · rintro ⟨x,d,hd,hx⟩
    have ht : d • (read G).symm x = 0 := by rw [← map_nsmul,hx,map_zero]
    obtain ⟨b,hb⟩ := extend_torsion h ((read G).symm x) ht (hu d hd)
    refine ⟨b,Subtype.ext ?_⟩
    change read G (_ ≫ b) = x
    exact (congrArg (read G) hb).trans ((read G).apply_symm_apply _)

end CondensedApex.Adelic
