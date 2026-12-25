import CondensedDeepExt.CrtAdeleColimit

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MonoidalCategory LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory CondensedDeep
namespace CondensedDeepExt

attribute [local instance] discrete_additive

/-- The additive subgroup of rational fractions with denominator a power of p. -/
abbrev Loc (p : ℕ) := (fraction (fixedBase p)).range

def locInteger (p : ℕ) : ℤ →+ Loc p :=
  (fraction (fixedBase p)).rangeRestrict.comp (Finsupp.singleAddHom 0)

lemma locInteger_val (p : ℕ) (a : ℤ) : (locInteger p a : ℚ) = a := by
  change fraction (fixedBase p) (Finsupp.single 0 a) = _
  rw [fraction_single, place, Nat.cast_one, div_one]

lemma locInteger_inj (p : ℕ) : Function.Injective (locInteger p) := by
  intro x y h
  apply Int.cast_injective (α := ℚ)
  rw [← locInteger_val p x, ← locInteger_val p y, h]

def locReduce (p : ℕ) : Loc p →+ Primary p :=
  (modInteger.comp (Loc p).subtype).codRestrict _ (by
    rintro ⟨x, y, rfl⟩
    exact ⟨y, rfl⟩)

lemma locReduce_onto (p : ℕ) : Function.Surjective (locReduce p) := by
  rintro ⟨x, y, rfl⟩
  exact ⟨(fraction (fixedBase p)).rangeRestrict y, rfl⟩

lemma locInteger_exact (p : ℕ) : Function.Exact (locInteger p) (locReduce p) := by
  intro x
  rw [Subtype.ext_iff]
  change modInteger (x : ℚ) = 0 ↔ ∃ a, locInteger p a = x
  rw [modInteger_exact _]
  apply exists_congr
  intro a
  rw [Subtype.ext_iff, locInteger_val]
  rfl

def localUnit (p : ℕ) : 𝟙_ LightCondAb ⟶ disc (Loc p) :=
  unitDiscrete.hom ≫ discreteArrow (locInteger p)

lemma localUnit_mod (p : ℕ) : localUnit p ≫ discreteArrow (locReduce p) = 0 := by
  rw [localUnit, Category.assoc, disc_zero (locInteger_exact p), comp_zero]

abbrev localBase (p : ℕ) := ShortComplex.mk (localUnit p)
  (discreteArrow (locReduce p)) (localUnit_mod p)

lemma local_base_exact (p : ℕ) : (localBase p).ShortExact := by
  let S := ShortComplex.mk (discreteArrow (locInteger p))
    (discreteArrow (locReduce p)) (disc_zero (locInteger_exact p))
  have e : localBase p ≅ S :=
    ShortComplex.isoMk unitDiscrete (Iso.refl _) (Iso.refl _) (by
      rw [Iso.refl_hom, Category.comp_id]; rfl) (by rw [Iso.refl_hom,
        Iso.refl_hom, Category.comp_id, Category.id_comp])
  exact (ShortComplex.shortExact_iff_of_iso e).mpr
    (disc_sequence (locInteger_inj p) (locInteger_exact p) (locReduce_onto p))

/-- The p-local field model as a light condensed abelian group. -/
abbrev LocalField (p : ℕ) := pushout (diagonal (fixedBase p)) (localUnit p)

def localFromH (p : ℕ) : Adic p ⟶ LocalField p := pushout.inl _ _
def localFromL (p : ℕ) : disc (Loc p) ⟶ LocalField p := pushout.inr _ _

lemma local_square (p : ℕ) : diagonal (fixedBase p) ≫ localFromH p = localUnit p ≫ localFromL p :=
  pushout.condition

def localToS (p : ℕ) : LocalField p ⟶ Circle (fixedBase p) :=
  pushout.desc (modDiagonal (fixedBase p)) 0 (by rw [diagonal_zero, comp_zero])

def localToD (p : ℕ) : LocalField p ⟶ disc (Primary p) :=
  pushout.desc 0 (discreteArrow (locReduce p)) (by rw [localUnit_mod, comp_zero])

lemma local_hs (p : ℕ) : localFromH p ≫ localToS p = modDiagonal (fixedBase p) :=
  pushout.inl_desc _ _ _

lemma local_ls (p : ℕ) : localFromL p ≫ localToS p = 0 := pushout.inr_desc _ _ _

lemma local_hd (p : ℕ) : localFromH p ≫ localToD p = 0 := pushout.inl_desc _ _ _

lemma local_ld (p : ℕ) : localFromL p ≫ localToD p = discreteArrow (locReduce p) :=
  pushout.inr_desc _ _ _

abbrev localSequenceL (p : ℕ) := ShortComplex.mk (localFromL p) (localToS p) (local_ls p)
abbrev localSequenceH (p : ℕ) := ShortComplex.mk (localFromH p) (localToD p) (local_hd p)

variable {p : ℕ}

theorem local_exact_l (hp : 2 ≤ p) : (localSequenceL p).ShortExact :=
  (diagonal_sequence (w := fixedBase p) (fun _ => hp)).push (localUnit p)

theorem local_exact_h (p : ℕ) : (localSequenceH p).ShortExact := by
  have hm : Mono (localUnit p) := (local_base_exact p).mono_f
  have he := disc_epi (locReduce_onto p)
  have hE : Epi (localToD p) := epi_of_epi_fac (local_ld p)
  refine { mono_f := inferInstanceAs (Mono (pushout.inl (diagonal (fixedBase p)) (localUnit p)))
           epi_g := hE
           exact := ShortComplex.exact_of_g_is_cokernel _ ?_ }
  apply CokernelCofork.IsColimit.ofπ' (localToD p) (local_hd p)
  intro X f hf
  have hk : localUnit p ≫ localFromL p ≫ f = 0 := by
    rw [← Category.assoc, ← local_square, Category.assoc, hf, comp_zero]
  let g := (local_base_exact p).exact.desc (localFromL p ≫ f) hk
  have hg : discreteArrow (locReduce p) ≫ g = localFromL p ≫ f :=
    (local_base_exact p).exact.g_desc _ hk
  refine ⟨g, ?_⟩
  apply pushout.hom_ext
  · change localFromH p ≫ localToD p ≫ g = _
    rw [← Category.assoc, local_hd, zero_comp]
    exact hf.symm
  · change localFromL p ≫ localToD p ≫ g = _
    rw [← Category.assoc, local_ld, hg]
    rfl

theorem local_circle_mul_iso (p : ℕ) : IsIso (p • 𝟙 (Circle (fixedBase p))) := by
  let t := tower (fixedBase p)
  let q := cokernel.π t
  have h : t = 𝟙 ProdZ - p • drop := by
    apply Pi.hom_ext
    intro i
    change tower (fixedBase p) ≫ prodπ i = _ ≫ prodπ i
    rw [tower_proj, Preadditive.sub_comp, Preadditive.nsmul_comp, drop_proj, Category.id_comp]
  have hc : t ≫ drop = drop ≫ t := by
    rw [h, Preadditive.sub_comp, Preadditive.nsmul_comp, Preadditive.comp_sub,
      Preadditive.comp_nsmul, Category.id_comp, Category.comp_id]
  let u := cokernel.desc t (drop ≫ q) (by
    rw [← Category.assoc, hc, Category.assoc]
    exact (by rw [show t ≫ q = 0 from cokernel.condition _, comp_zero]))
  have hu : p • u = 𝟙 _ := by
    apply (cancel_epi q).mp
    have hq : (𝟙 ProdZ - p • drop) ≫ q = 0 := by rw [← h]; exact cokernel.condition _
    rw [Preadditive.sub_comp, Category.id_comp, Preadditive.nsmul_comp, sub_eq_zero] at hq
    rw [Preadditive.comp_nsmul, Category.comp_id, show q ≫ u = drop ≫ q from
      cokernel.π_desc _ _ _, ← hq]
  exact ⟨u, by rw [Preadditive.nsmul_comp, Category.id_comp, hu],
    by rw [Preadditive.comp_nsmul, Category.comp_id, hu]⟩

lemma loc_mul (hp : 2 ≤ p) : Function.Bijective (fun x : Loc p => p • x) := by
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  constructor
  · intro x y e
    apply Subtype.ext
    have h : (p • x : Loc p).val = (p • y : Loc p).val := congrArg Subtype.val e
    rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_nsmul, nsmul_eq_mul, nsmul_eq_mul] at h
    exact mul_left_cancel₀ hp' h
  · intro x
    obtain ⟨i,a,h⟩ := (fraction_range (w := fixedBase p) (fun _ => hp) _).mp x.2
    refine ⟨(fraction (fixedBase p)).rangeRestrict (Finsupp.single (i+1) a), Subtype.ext ?_⟩
    rw [AddSubgroup.coe_nsmul, nsmul_eq_mul]
    change (p : ℚ) * fraction (fixedBase p) (Finsupp.single (i+1) a) = _
    rw [fraction_single, place, Nat.cast_mul, ← h]
    change (p : ℚ) * ((a : ℚ) / (p * (place (fixedBase p) i : ℚ))) = _
    rw [← mul_div_assoc, mul_div_mul_left _ _ hp']

lemma discrete_mul_iso {A : Type} [AddCommGroup A]
    (h : Function.Bijective (fun x : A => p • x)) : IsIso (p • 𝟙 (disc A)) := by
  have hm : Function.Bijective (p • AddMonoidHom.id A) := h
  have hi := disc_mono hm.injective
  have he := disc_epi hm.surjective
  have eq : discreteArrow (p • AddMonoidHom.id A) = p • 𝟙 (disc A) := by
    change discreteFunctor.map _ = p • 𝟙 (discreteFunctor.obj (ModuleCat.of ℤ A))
    rw [← discreteFunctor.map_id, ← discreteFunctor.map_nsmul]
    congr 1
  rw [← eq]
  exact isIso_of_mono_of_epi _

theorem local_mul_iso (hp : 2 ≤ p) : IsIso (p • 𝟙 (LocalField p)) :=
  scalar_sequence_iso (local_exact_l hp) p (discrete_mul_iso (loc_mul hp))
    (local_circle_mul_iso p)

end CondensedDeepExt
