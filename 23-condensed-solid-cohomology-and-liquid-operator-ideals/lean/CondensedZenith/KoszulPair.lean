import CondensedApex.Division

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace CondensedZenith.Koszul
local notation "A" => LightCondAb

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
variable {B D E F : A}

/-- The two differentials, in homological degrees two and one. -/
def second (x y : B ⟶ B) : B ⟶ B ⊞ B := biprod.lift (-y) x

def first (x y : B ⟶ B) : B ⊞ B ⟶ B := biprod.desc x y

lemma first_vanish {x y : B ⟶ B} {u : B ⟶ E} :
    first x y ≫ u = 0 ↔ x ≫ u = 0 ∧ y ≫ u = 0 := by
  constructor
  · intro h
    constructor
    · simpa only [first,← Category.assoc,biprod.inl_desc,comp_zero] using
        congrArg ((biprod.inl : B ⟶ B ⊞ B) ≫ ·) h
    · simpa only [first,← Category.assoc,biprod.inr_desc,comp_zero] using
        congrArg ((biprod.inr : B ⟶ B ⊞ B) ≫ ·) h
  rintro ⟨h,k⟩
  apply biprod.hom_ext'
  · rw [← Category.assoc,first,biprod.inl_desc,h,comp_zero]
  · rw [← Category.assoc,first,biprod.inr_desc,k,comp_zero]

lemma exact_of_desc {f : B ⟶ D} {g : D ⟶ E} (w : f ≫ g = 0)
    (h : ∀ (T : A) (u : D ⟶ T), f ≫ u = 0 → ∃ v, g ≫ v = u) :
    (ShortComplex.mk f g w).Exact := by
  rw [ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero]
  obtain ⟨v,hv⟩ := h _ (cokernel.π f) (cokernel.condition f)
  change kernel.ι g ≫ cokernel.π f = 0
  rw [← hv,← Category.assoc,kernel.condition,zero_comp]

lemma exact_of_lift {f : B ⟶ D} {g : D ⟶ E} (w : f ≫ g = 0)
    (h : ∀ (T : A) (u : T ⟶ D), u ≫ g = 0 → ∃ v, v ≫ f = u) :
    (ShortComplex.mk f g w).Exact := by
  rw [ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero]
  obtain ⟨v,hv⟩ := h _ (kernel.ι g) (kernel.condition g)
  change kernel.ι g ≫ cokernel.π f = 0
  rw [← hv,Category.assoc,cokernel.condition,comp_zero]

def quotientIso {f : B ⟶ D} {g : D ⟶ E} {w : f ≫ g = 0}
    (h : (ShortComplex.mk f g w).Exact) (he : Epi g) :
    cokernel f ≅ E where
  hom := cokernel.desc _ _ w
  inv := h.desc (cokernel.π f) (cokernel.condition f)
  hom_inv_id := by
    apply (cancel_epi (cokernel.π f)).mp
    rw [← Category.assoc,cokernel.π_desc,Category.comp_id]
    exact h.g_desc _ _
  inv_hom_id := by
    apply (cancel_epi g).mp
    have ht : g ≫ h.desc (cokernel.π f) (cokernel.condition f) = _ := h.g_desc _ _
    rw [← Category.assoc,ht,cokernel.π_desc,Category.comp_id]

variable {x y : B ⟶ B} {π : B ⟶ D} {t : D ⟶ D} {q : D ⟶ E}

lemma d_squared (c : x ≫ y = y ≫ x) : second x y ≫ first x y = 0 := by
  rw [second,first,biprod.lift_desc,Preadditive.neg_comp,c,neg_add_cancel]

lemma second_mono (m : Mono x) (y : B ⟶ B) : Mono (second x y) :=
  mono_of_mono_fac (show second x y ≫ biprod.snd = x from biprod.lift_snd _ _)

lemma relations {w : x ≫ π = 0} (s : (ShortComplex.mk x π w).ShortExact)
    (c : x ≫ y = y ≫ x) (a : y ≫ π = π ≫ t) (m : Mono t) :
    (ShortComplex.mk (second x y) (first x y) (d_squared c)).Exact := by
  have mx : Mono x := s.mono_f
  apply exact_of_lift
  intro T u h
  have ht : (u ≫ biprod.fst) ≫ x + (u ≫ biprod.snd) ≫ y = 0 := by
    rw [first,biprod.desc_eq,Preadditive.comp_add] at h
    rwa [Category.assoc,Category.assoc]
  have hz : (u ≫ biprod.snd) ≫ π = 0 := by
    apply (cancel_mono t).mp
    have e := congrArg (· ≫ π) ht
    rw [Preadditive.add_comp,Category.assoc,w,comp_zero,zero_add,Category.assoc,a] at e
    rw [Category.assoc,zero_comp]
    exact e.trans zero_comp
  obtain ⟨v,hv⟩ := s.exact.lift' _ hz
  change v ≫ x = u ≫ biprod.snd at hv
  refine ⟨v,biprod.hom_ext _ _ ?_ ?_⟩
  · apply (cancel_mono x).mp
    rw [Category.assoc v (second x y) biprod.fst,second,biprod.lift_fst,Preadditive.comp_neg,Preadditive.neg_comp,
      Category.assoc,← c,← Category.assoc,hv]
    exact (eq_neg_of_add_eq_zero_left ht).symm
  rw [Category.assoc,second,biprod.lift_snd,hv]

lemma mod_relations (h : x ≫ π = 0) (k : t ≫ q = 0) (a : y ≫ π = π ≫ t) :
    first x y ≫ π ≫ q = 0 := by
  apply first_vanish.mpr
  exact ⟨by rw [← Category.assoc,h,zero_comp],by rw [← Category.assoc,a,Category.assoc,k,comp_zero]⟩

lemma joint {w : x ≫ π = 0} (s : (ShortComplex.mk x π w).ShortExact)
    {z : t ≫ q = 0} (b : (ShortComplex.mk t q z).ShortExact)
    (a : y ≫ π = π ≫ t) :
    (ShortComplex.mk (first x y) (π ≫ q) (mod_relations w z a)).Exact := by
  have : Epi π := s.epi_g
  have : Epi q := b.epi_g
  apply exact_of_desc
  intro T u h
  obtain ⟨hx, hy⟩ := first_vanish.mp h
  obtain ⟨v,hv⟩ := s.exact.desc' u hx
  change π ≫ v = u at hv
  have ht : t ≫ v = 0 := by
    apply (cancel_epi π).mp
    rw [← Category.assoc,← a,Category.assoc,hv,hy,comp_zero]
  obtain ⟨l,hl⟩ := b.exact.desc' v ht
  change q ≫ l = v at hl
  exact ⟨l,by rw [Category.assoc,hl,hv]⟩

/-- A two-step resolution of the displayed common quotient in the abelian category. -/
structure Resolution (x y : B ⟶ B) (u : B ⟶ E) : Prop where
  commute : x ≫ y = y ≫ x
  mono : Mono (second x y)
  exactAtPair : (ShortComplex.mk (second x y) (first x y) (d_squared commute)).Exact
  annihilate : first x y ≫ u = 0
  exactAtBase : (ShortComplex.mk (first x y) u annihilate).Exact
  epi : Epi u

theorem of_regular {w : x ≫ π = 0} (s : (ShortComplex.mk x π w).ShortExact)
    {z : t ≫ q = 0} (b : (ShortComplex.mk t q z).ShortExact)
    (c : x ≫ y = y ≫ x) (a : y ≫ π = π ≫ t) : Resolution x y (π ≫ q) := by
  have : Epi π := s.epi_g
  have : Epi q := b.epi_g
  exact ⟨c,second_mono s.mono_f y,relations s c a b.mono_f,mod_relations w z a,
    joint s b a,inferInstance⟩

end CondensedZenith.Koszul
