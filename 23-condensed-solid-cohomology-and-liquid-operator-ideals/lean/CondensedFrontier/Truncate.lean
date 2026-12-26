import CondensedFrontier.Residue
import CondensedFrontier.Shift

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.MonoidalCategory
open LiquidNullSequence DerivedCondensed.Light CondensedAnalytic.LiquidTheory
open CondensedDeep CondensedDeepExt
namespace CondensedFrontier
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
local notation "Fr" => LiquidNullSequence.Free

variable {X Y : A} {p i k : ℕ}

def shiftIter (X : A) : ℕ → (productSpace X ⟶ productSpace X)
  | 0 => 𝟙 _
  | k+1 => shiftIter X k ≫ shiftRight X

lemma shiftIter_zero (h : i < k) : shiftIter X k ≫ coord X i = 0 := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [shiftIter,Category.assoc]
    cases i with
    | zero => rw [shift_zero,comp_zero]
    | succ i => rw [shift_succ,ih (by omega)]

lemma single_shift (i : ℕ) : single X i ≫ shiftRight X = single X (i+1) := by
  apply Pi.hom_ext
  intro j
  change _ ≫ coord _ j = _ ≫ coord _ j
  rw [Category.assoc,single_coord]
  cases j with
  | zero => rw [shift_zero,comp_zero,ite_eq_right (Nat.succ_ne_zero _)]
  | succ j => rw [shift_succ,single_coord]; simp

lemma truncated_zero (f : productSpace X ⟶ Y) (ht : shiftIter X k ≫ f = 0)
    (hs : ∀ j < k, single X j ≫ f = 0) : f = 0 := by
  induction k generalizing f with
  | zero => rwa [shiftIter,Category.id_comp] at ht
  | succ k ih =>
    rw [shiftIter,Category.assoc] at ht
    have he := ih (shiftRight X ≫ f) ht (by
      intro i hi
      rw [← Category.assoc,single_shift,hs _ (by omega)])
    rw [← Category.id_comp f,← split_product,Preadditive.add_comp,Category.assoc,Category.assoc,
      hs _ (Nat.zero_lt_succ _),he,comp_zero,comp_zero,add_zero]

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

abbrev layers (p k : ℕ) : Fin k → A := fun _ => residue p
abbrev jet (p k : ℕ) := ⨁ layers p k

def jetMap (p k : ℕ) : series p ⟶ jet p k :=
  biproduct.lift (f := layers p k) (fun i => coord (Adic p) i.val ≫ cokernel.π (mulAdic p))

lemma jet_single (i : Fin k) : single (Adic p) i.val ≫ jetMap p k =
    cokernel.π (mulAdic p) ≫ biproduct.ι (layers p k) i := by
  apply biproduct.hom_ext
  intro j
  rw [Category.assoc,jetMap,biproduct.lift_π,← Category.assoc,single_coord,
    Category.assoc,biproduct.ι_π]
  by_cases h : i = j
  · subst j
    simp
  · rw [dite_eq_right h,ite_eq_right (fun e => h (Fin.ext e)),zero_comp,comp_zero]
lemma jet_epi (p k : ℕ) : Epi (jetMap p k) := by
  apply Preadditive.epi_of_cancel_zero
  intro Y g h
  apply biproduct.hom_ext'
  intro i
  apply (cancel_epi (cokernel.π (mulAdic p))).mp
  rw [← Category.assoc,← jet_single,Category.assoc,h,comp_zero,comp_zero,comp_zero]

lemma jet_relations (p k : ℕ) :
    p • jetMap p k = 0 ∧ shiftIter (Adic p) k ≫ jetMap p k = 0 := by
  constructor
  · apply biproduct.hom_ext
    intro i
    rw [Preadditive.nsmul_comp,jetMap,biproduct.lift_π,← Preadditive.comp_nsmul,
      mult_zero,comp_zero,zero_comp]
  · apply biproduct.hom_ext
    intro i
    rw [Category.assoc,jetMap,biproduct.lift_π,← Category.assoc,shiftIter_zero i.isLt,zero_comp,
      zero_comp]

theorem jet_desc (f : series p ⟶ Y) (hp : p • f = 0) (ht : shiftIter (Adic p) k ≫ f = 0) :
    ∃! g : jet p k ⟶ Y, jetMap p k ≫ g = f := by
  have := jet_epi p k
  let a (i : Fin k) := cokernel.desc (mulAdic p) (single (Adic p) i.val ≫ f) (by
    rw [mulAdic,Preadditive.nsmul_comp,Category.id_comp,← Preadditive.comp_nsmul,hp,comp_zero])
  let g := biproduct.desc (f := layers p k) a
  have he : jetMap p k ≫ g = f := by
    apply sub_eq_zero.mp
    apply truncated_zero (k := k)
    · rw [Preadditive.comp_sub,ht,← Category.assoc,(jet_relations p k).2,zero_comp,sub_zero]
    intro i hi
    let j : Fin k := ⟨i,hi⟩
    rw [Preadditive.comp_sub,← Category.assoc,jet_single j,Category.assoc]
    unfold g a
    rw [biproduct.ι_desc,cokernel.π_desc,sub_self]
  exact ⟨g,he,fun h hh => (cancel_epi (jetMap p k)).mp (hh.trans he.symm)⟩

end CondensedFrontier
