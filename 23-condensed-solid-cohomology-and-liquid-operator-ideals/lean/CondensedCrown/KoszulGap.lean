import CondensedCrown.KoszulStairDual

/-! A non-flat quotient with an embedded residue field. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits
open CondensedDeep CondensedDeepExt CondensedFrontier CondensedApex.Division
open CondensedZenith.Koszul
namespace CondensedCrown.Weierstrass
local notation "A" => LightCondAb

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
variable {p : ℕ} {X : A}

lemma constant_epi (X : A) : Epi (coord X 0) :=
  epi_of_epi_fac (show single X 0 ≫ coord X 0 = 𝟙 _ by rw [single_coord,ite_eq_left rfl])

lemma constant_exact (X : A) :
    (ShortComplex.mk (shiftRight X) (coord X 0) (shift_zero X)).Exact := by
  apply exact_of_desc
  intro T u hu
  refine ⟨single X 0 ≫ u,?_⟩
  have e := congrArg (· ≫ u) (split_product X)
  rwa [Preadditive.add_comp,Category.assoc,Category.assoc,hu,comp_zero,
    add_zero,Category.id_comp] at e

def two (X : A) : productSpace X ⟶ X ⊞ X := biprod.lift (coord X 0) (coord X 1)

lemma two_zero_shift (X : A) : shiftIter X 2 ≫ two X = 0 := by
  apply biprod.hom_ext
  · rw [Category.assoc,two,biprod.lift_fst,shiftIter_zero (by decide : 0 < 2),zero_comp]
  rw [Category.assoc,two,biprod.lift_snd,shiftIter_zero (by decide : 1 < 2),zero_comp]

lemma take_first (X : A) : single X 0 ≫ two X = biprod.inl := by
  apply biprod.hom_ext
  · rw [Category.assoc,two,biprod.lift_fst,single_coord,ite_eq_left rfl,biprod.inl_fst]
  rw [Category.assoc,two,biprod.lift_snd,single_coord,ite_eq_right (by decide),biprod.inl_snd]

lemma take_second (X : A) : single X 1 ≫ two X = biprod.inr := by
  apply biprod.hom_ext
  · rw [Category.assoc,two,biprod.lift_fst,single_coord,ite_eq_right (by decide),biprod.inr_fst]
  rw [Category.assoc,two,biprod.lift_snd,single_coord,ite_eq_left rfl,biprod.inr_snd]

lemma two_epi (X : A) : Epi (two X) := by
  apply Preadditive.epi_of_cancel_zero
  intro T u hu
  apply biprod.hom_ext'
  · rw [← take_first,Category.assoc,hu,comp_zero,comp_zero]
  rw [← take_second,Category.assoc,hu,comp_zero,comp_zero]

lemma two_exact (X : A) :
    (ShortComplex.mk (shiftIter X 2) (two X) (two_zero_shift X)).Exact := by
  apply exact_of_desc
  intro T u hu
  let g := biprod.desc (single X 0 ≫ u) (single X 1 ≫ u)
  refine ⟨g,sub_eq_zero.mp ?_⟩
  apply truncated_zero (k := 2)
  · rw [Preadditive.comp_sub,hu,← Category.assoc,two_zero_shift,zero_comp,sub_zero]
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · rw [Preadditive.comp_sub,← Category.assoc,take_first]
    unfold g
    rw [biprod.inl_desc,sub_self]
  rw [Preadditive.comp_sub,← Category.assoc,take_second]
  unfold g
  rw [biprod.inr_desc,sub_self]

def headPair (p : ℕ) : plane p ⟶ Adic p ⊞ Adic p := coord (series p) 0 ≫ two (Adic p)

def headRelations (p : ℕ) : plane p ⊞ plane p ⟶ plane p :=
  first (shiftRight (series p)) (yShift p 2)

lemma head_zero (p : ℕ) : headRelations p ≫ headPair p = 0 :=
  compose_zero (shift_zero (series p)) (two_zero_shift (Adic p)) (power_coord _ _)

lemma head_exact (p : ℕ) :
    (ShortComplex.mk (headRelations p) (headPair p) (head_zero p)).Exact :=
  compose_exact (constant_exact (series p)) (two_exact (Adic p))
    (constant_epi _) (constant_epi _) (two_epi _) (power_coord _ _)

def lowerMod (p : ℕ) : Adic p ⊞ Adic p ⟶ Adic p ⊞ residue p :=
  biprod.map (𝟙 _) (cokernel.π (mulAdic p))

lemma lower_zero (p : ℕ) :
    (mulAdic p ≫ biprod.inr) ≫ lowerMod p = 0 := by
  rw [Category.assoc,lowerMod,biprod.inr_map,← Category.assoc,cokernel.condition,zero_comp]

lemma lower_exact (p : ℕ) :
    (ShortComplex.mk (mulAdic p ≫ biprod.inr) (lowerMod p) (lower_zero p)).Exact := by
  apply exact_of_desc
  intro T u hu
  rw [Category.assoc] at hu
  let g := cokernel.desc _ _ hu
  refine ⟨biprod.desc (biprod.inl ≫ u) g,?_⟩
  apply biprod.hom_ext'
  · rw [← Category.assoc,lowerMod,biprod.inl_map,Category.id_comp,biprod.inl_desc]
  rw [← Category.assoc,lowerMod,biprod.inr_map,Category.assoc,biprod.inr_desc]
  exact cokernel.π_desc _ _ _

lemma lower_epi (p : ℕ) : Epi (lowerMod p) := by
  apply Preadditive.epi_of_cancel_zero
  intro T u hu
  unfold lowerMod at hu
  apply biprod.hom_ext'
  · rw [← Category.id_comp (biprod.inl : Adic p ⟶ Adic p ⊞ residue p),
      ← biprod.inl_map (𝟙 _) (cokernel.π (mulAdic p)),Category.assoc,hu,comp_zero,comp_zero]
  apply (cancel_epi (cokernel.π (mulAdic p))).mp
  rw [← Category.assoc,← biprod.inr_map (𝟙 _) (cokernel.π (mulAdic p)),Category.assoc,hu,
    comp_zero,comp_zero,comp_zero]

lemma shifted_heads (p : ℕ) : (p • yShift p 1) ≫ headPair p =
    (coord (series p) 0 ≫ coord (Adic p) 0) ≫ mulAdic p ≫ biprod.inr := by
  have es : shiftIter (Adic p) 1 = shiftRight _ := by simp [shiftIter]
  apply biprod.hom_ext
  · rw [Preadditive.nsmul_comp,Preadditive.nsmul_comp,headPair,yShift,es,
      Category.assoc,Category.assoc,two,biprod.lift_fst,← Category.assoc,power_coord,
      Category.assoc,shift_zero,comp_zero,smul_zero,Category.assoc,Category.assoc (mulAdic p),biprod.inr_fst,
      comp_zero,comp_zero]
  rw [Preadditive.nsmul_comp,Preadditive.nsmul_comp,headPair,yShift,es,
    Category.assoc,Category.assoc,two,biprod.lift_snd,← Category.assoc,power_coord,
    Category.assoc,shift_succ,Category.assoc,Category.assoc (mulAdic p),biprod.inr_snd,mulAdic,
    Category.comp_id,Preadditive.comp_nsmul,Category.comp_id]

/-- The actual quotient by X, Y² and pY. -/
abbrev embedded (p : ℕ) := cokernel (biprod.desc (headRelations p) (p • yShift p 1))

def embedded_quotient (p : ℕ) : embedded p ≅ Adic p ⊞ residue p := by
  have := constant_epi (series p)
  have := constant_epi (Adic p)
  have := two_epi (Adic p)
  have hq : Epi (headPair p) := by unfold headPair; infer_instance
  have := lower_epi p
  exact quotientIso (compose_exact (head_exact p) (lower_exact p) hq inferInstance this
    (shifted_heads p)) inferInstance

end CondensedCrown.Weierstrass
