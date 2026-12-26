import CondensedZenith.KoszulPair
import Mathlib.Logic.Equiv.Fin.Basic

noncomputable section
open CategoryTheory CategoryTheory.Limits
open CondensedApex.Division
namespace CondensedZenith.Koszul
local notation "A" => LightCondAb

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
variable {X Y Z : A} {d e : ℕ}

def diagonalMap (d : ℕ) (f : X ⟶ Y) : block X d ⟶ block Y d :=
  biproduct.map (f := windows X d) (g := windows Y d) (fun _ => f)

lemma diagonal_comp (d : ℕ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    diagonalMap d f ≫ diagonalMap d g = diagonalMap d (f ≫ g) := by
  apply biproduct.hom_ext
  intro i
  rw [Category.assoc,diagonalMap,diagonalMap,diagonalMap,biproduct.map_π,
    ← Category.assoc,biproduct.map_π,biproduct.map_π,Category.assoc]

lemma diagonal_scale (d p : ℕ) (X : A) :
    diagonalMap d (p • 𝟙 X) = p • 𝟙 (block X d) := by
  apply biproduct.hom_ext
  intro i
  rw [diagonalMap,biproduct.map_π,Preadditive.comp_nsmul,Preadditive.nsmul_comp,
    Category.id_comp,Category.comp_id]

lemma diagonal_mono (d : ℕ) {f : X ⟶ Y} (h : Mono f) : Mono (diagonalMap d f) := by
  apply Preadditive.mono_of_cancel_zero
  intro V g hg
  apply biproduct.hom_ext
  intro i
  apply (cancel_mono f).mp
  rw [Category.assoc,← show diagonalMap d f ≫ biproduct.π (windows Y d) i =
    biproduct.π (windows X d) i ≫ f by rw [diagonalMap,biproduct.map_π],← Category.assoc,hg,
    zero_comp,zero_comp,zero_comp]

lemma diagonal_epi (d : ℕ) {f : X ⟶ Y} (h : Epi f) : Epi (diagonalMap d f) := by
  apply Preadditive.epi_of_cancel_zero
  intro V g hg
  apply biproduct.hom_ext'
  intro i
  apply (cancel_epi f).mp
  rw [← Category.assoc,← show biproduct.ι (windows X d) i ≫ diagonalMap d f =
    f ≫ biproduct.ι (windows Y d) i by rw [diagonalMap,biproduct.ι_map],Category.assoc,hg,
    comp_zero,comp_zero,comp_zero]

lemma diagonal_zero (d : ℕ) {f : X ⟶ Y} {g : Y ⟶ Z} (h : f ≫ g = 0) :
    diagonalMap d f ≫ diagonalMap d g = 0 := by
  rw [diagonal_comp,h]
  apply biproduct.hom_ext'
  intro i
  rw [diagonalMap,biproduct.ι_map,zero_comp,comp_zero]

lemma diagonal_exact (d : ℕ) {f : X ⟶ Y} {g : Y ⟶ Z} {w : f ≫ g = 0}
    (h : (ShortComplex.mk f g w).ShortExact) :
    (ShortComplex.mk (diagonalMap d f) (diagonalMap d g) (diagonal_zero d w)).ShortExact := by
  have : Epi g := h.epi_g
  refine ShortComplex.ShortExact.mk' ?_ (diagonal_mono d h.mono_f) (diagonal_epi d h.epi_g)
  apply exact_of_desc
  intro V u hu
  have zi (i : Fin d) : f ≫ biproduct.ι (windows Y d) i ≫ u = 0 := by
    rw [← Category.assoc,← show biproduct.ι (windows X d) i ≫ diagonalMap d f =
      f ≫ biproduct.ι (windows Y d) i by rw [diagonalMap,biproduct.ι_map],Category.assoc,hu,comp_zero]
  choose v hv using fun i => h.exact.desc' _ (zi i)
  refine ⟨biproduct.desc (f := windows Z d) v,?_⟩
  apply biproduct.hom_ext'
  intro i
  rw [← Category.assoc,diagonalMap,biproduct.ι_map,Category.assoc,biproduct.ι_desc]
  exact hv i

/-- Flatten a finite rectangle, including the cases in which one side is empty. -/
def rectangle (X : A) (d e : ℕ) : block (block X e) d ≅ block X (d*e) := by
  let a : Fin d × Fin e ≃ Fin (d*e) := finProdFinEquiv
  let m (ij : Fin d × Fin e) : block (block X e) d ⟶ X :=
    biproduct.π (windows (block X e) d) ij.1 ≫ biproduct.π (windows X e) ij.2
  let n (k : Fin (d*e)) := biproduct.π (windows X (d*e)) k
  let u := biproduct.lift (f := windows X (d*e)) fun k => m (a.symm k)
  let v := biproduct.lift (f := windows (block X e) d) fun i =>
    biproduct.lift (f := windows X e) fun j => n (a (i,j))
  have hu (k : Fin (d*e)) : u ≫ n k = m (a.symm k) := biproduct.lift_π _ _
  have hv (ij : Fin d × Fin e) : v ≫ m ij = n (a ij) := by
    unfold v m
    rw [← Category.assoc,biproduct.lift_π,biproduct.lift_π]
  refine ⟨u,v,?_,?_⟩
  · apply biproduct.hom_ext
    intro i
    apply biproduct.hom_ext
    intro j
    rw [Category.assoc,Category.assoc,Category.id_comp]
    change u ≫ v ≫ m (i,j) = m (i,j)
    rw [hv,hu,a.symm_apply_apply]
  apply biproduct.hom_ext
  intro k
  change (v ≫ u) ≫ n k = 𝟙 _ ≫ n k
  rw [Category.assoc,hu,hv,a.apply_symm_apply,Category.id_comp]

def oneBlock (X : A) : block X 1 ≅ X where
  hom := biproduct.π (windows X 1) 0
  inv := biproduct.ι (windows X 1) 0
  hom_inv_id := by
    apply biproduct.hom_ext
    intro i
    rw [Subsingleton.elim i 0,Category.assoc,biproduct.ι_π_self,Category.comp_id,Category.id_comp]
  inv_hom_id := biproduct.ι_π_self _ _

end CondensedZenith.Koszul
