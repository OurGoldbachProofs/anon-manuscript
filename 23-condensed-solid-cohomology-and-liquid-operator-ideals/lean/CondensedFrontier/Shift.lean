import CondensedFrontier.Difference

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.MonoidalCategory
open LiquidNullSequence DerivedCondensed.Light CondensedAnalytic.LiquidTheory
open CondensedDeep CondensedDeepExt
namespace CondensedFrontier
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
local notation "Fr" => LiquidNullSequence.Free

variable {p : ℕ}

def shiftRight (X : A) : productSpace X ⟶ productSpace X :=
  assemble fun i => if i = 0 then 0 else coord X (i-1)

def shiftLeft (X : A) : productSpace X ⟶ productSpace X :=
  assemble fun i => coord X (i+1)

lemma shift_zero (X : A) : shiftRight X ≫ coord X 0 = 0 := by
  rw [shiftRight,assemble_coord,ite_eq_left rfl]

lemma shift_succ (X : A) (i : ℕ) : shiftRight X ≫ coord X (i+1) = coord X i := by
  rw [shiftRight,assemble_coord,ite_eq_right (Nat.succ_ne_zero i),Nat.add_sub_cancel]

lemma shift_split (X : A) : shiftRight X ≫ shiftLeft X = 𝟙 _ := by
  apply Pi.hom_ext
  intro i
  change _ ≫ coord X i = _ ≫ coord X i
  rw [Category.assoc,shiftLeft,assemble_coord,shift_succ,Category.id_comp]

def single (X : A) (i : ℕ) : X ⟶ productSpace X :=
  assemble fun j => if i = j then 𝟙 X else 0

lemma single_coord (X : A) (i j : ℕ) :
    single X i ≫ coord X j = if i = j then 𝟙 X else 0 :=
  assemble_coord _ j

lemma split_product (X : A) :
    coord X 0 ≫ single X 0 + shiftLeft X ≫ shiftRight X = 𝟙 _ := by
  apply Pi.hom_ext
  intro i
  change _ ≫ coord X i = _ ≫ coord X i
  rw [Preadditive.add_comp,Category.assoc,Category.assoc,single_coord,Category.id_comp]
  cases i with
  | zero => rw [ite_eq_left rfl,shift_zero,comp_zero,add_zero,Category.comp_id]
  | succ i =>
    rw [ite_eq_right (Nat.succ_ne_zero _).symm,comp_zero,zero_add,shift_succ,
      shiftLeft,assemble_coord]

abbrev specialMap (p : ℕ) : series p ⟶ series p :=
  shiftRight (Adic p) - p • 𝟙 _

lemma special_factor (p : ℕ) :
    specialMap p = shiftRight (Adic p) ≫ (differenceMap p).app (Adic p) := by
  apply Pi.hom_ext
  intro i
  change _ ≫ coord (Adic p) i = _ ≫ coord (Adic p) i
  rw [specialMap,Preadditive.sub_comp,Preadditive.nsmul_comp,Category.id_comp,
    Category.assoc,difference_coord,Preadditive.comp_sub,Preadditive.comp_nsmul,shift_succ]

def constantTerm (X : A) : cokernel (shiftRight X) ≅ X where
  hom := cokernel.desc _ _ (shift_zero X)
  inv := single X 0 ≫ cokernel.π _
  hom_inv_id := by
    apply (cancel_epi (cokernel.π (shiftRight X))).mp
    have he := congrArg (fun f => f ≫ cokernel.π (shiftRight X)) (split_product X)
    rw [Preadditive.add_comp,Category.assoc,Category.assoc,cokernel.condition,
      comp_zero,add_zero,Category.id_comp] at he
    rw [← Category.assoc,cokernel.π_desc,Category.comp_id,he]
  inv_hom_id := by rw [Category.assoc,cokernel.π_desc,single_coord,ite_eq_left rfl]

def specialization (hp : 2 ≤ p) : cokernel (specialMap p) ≅ Adic p := by
  have := difference_iso hp
  rw [special_factor]
  exact cokernelCompIsIso _ _ ≪≫ constantTerm _

theorem special_ext (hp : 2 ≤ p) (n : ℕ) :
    Subsingleton (Ext.{0} (cokernel (specialMap p)) (Adic p) (n+1)) := by
  have := adic_self_ext hp n
  exact (extSourceIso _ (specialization hp) (n+1)).toEquiv.subsingleton

end CondensedFrontier
