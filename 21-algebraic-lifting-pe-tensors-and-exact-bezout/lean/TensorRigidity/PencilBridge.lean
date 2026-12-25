import TensorRigidity.PencilListProject
import TensorRigidity.MinorCore
import TensorRigidity.SeparateFactorFlatten

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TensorRigidity.Pencil
open Matrix LinearMap Module

open MvPolynomial TensorRigidity.Separate
variable {K ι J : Type*} [Field K] [DecidableEq J]

/-- Expose one selected tail position as the second label. -/
def peel (j : J) :
    Matrix ι (J → ι) K →ₗ[K] Matrix ι (ι × ({k : J // k ≠ j} → ι)) K where
  toFun T := T.submatrix _root_.id (Equiv.piSplitAt j (fun _ => ι)).symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def tailMonomial [Fintype J] (j : J) (t : {k : J // k ≠ j} → ι) :
    MvPolynomial ι K := ∏ k, X (t k)

theorem peel_rank [Fintype ι] [Fintype J] (j : J) (T : Matrix ι (J → ι) K) :
    (peel j T).rank = T.rank :=
  T.rank_submatrix (Equiv.refl ι) (Equiv.piSplitAt j (fun _ => ι)).symm

theorem peel_form [Fintype ι] [Fintype J] [Fintype K] {p e : ℕ} [ExpChar K p]
    (j : J) (T : Matrix ι (J → ι) K) (v : ι → K) (h : HasForm T v)
    (hd : Fintype.card (Option J) = p ^ e) :
    Minor.Form (peel j T) (tailMonomial j)
      (fun i => (iterateFrobeniusEquiv K p e).symm (v i)) (p ^ e) := by
  unfold Minor.Form
  have hv (i : ι) : ((iterateFrobeniusEquiv K p e).symm (v i)) ^ p ^ e = v i :=
    (iterateFrobeniusEquiv K p e).apply_symm_apply _
  rw [sum_pow_char_pow p e]
  simp only [mul_pow, ← map_pow, hv]
  unfold HasForm at h
  rw [hd] at h
  rw [← h]
  simp_rw [← Fintype.sum_prod_type']
  symm
  let E := (Equiv.piOptionEquivProd (β := fun _ : Option J => ι)).trans
    ((Equiv.refl ι).prodCongr (Equiv.piSplitAt j (fun _ => ι)))
  apply Fintype.sum_equiv E
  intro w
  rw [Fintype.prod_option, Fintype.prod_eq_mul_prod_subtype_ne (fun k => X (w (some k))) j]
  change C (letter T w) * (X (w none) * (X (w (some j)) * _)) =
    C (T (w none) ((Equiv.piSplitAt j (fun _ => ι)).symm
      ((Equiv.piSplitAt j (fun _ => ι)) (w ∘ some)))) * X (w none) * X (w (some j)) * _
  rw [Equiv.symm_apply_apply]
  simp only [letter, tailMonomial, mul_assoc]
  rfl

/-- Varying a single letter of a word traces a column of that position's
flattening. This avoids choosing a default letter for an empty alphabet. -/
def positionColumn (T : Matrix ι (J → ι) K) (l : Option J)
    (w : Option J → ι) (i : ι) := letter T (Function.update w l i)

theorem peel_column (j : J) (T : Matrix ι (J → ι) K) (w : Option J → ι) :
    positionColumn T none w =
      (peel j T).col ((Equiv.piSplitAt j (fun _ => ι)) (w ∘ some)) := by
  funext i
  change T _ _ = T i ((Equiv.piSplitAt j (fun _ => ι)).symm
    ((Equiv.piSplitAt j (fun _ => ι)) (w ∘ some)))
  rw [Equiv.symm_apply_apply]
  simp [Function.comp_def]

theorem peel_second (j : J) (T : Matrix ι (J → ι) K) (w : Option J → ι) :
    positionColumn T (some j) w =
      (swapFirst (peel j T)).col (w none, fun k => w (some k.val)) := by
  funext i
  unfold positionColumn letter
  change T _ _ = T (w none) ((Equiv.piSplitAt j (fun _ => ι)).symm
    (i, fun k => w (some k.val)))
  congr 1
  funext l
  by_cases h : l = j
  · subst l
    simp [Equiv.piSplitAt_symm_apply]
  simp [Equiv.piSplitAt_symm_apply, h]

theorem position_move {K : Type*} (T : Matrix ι (J → ι) K) (l : Option J)
    (h : TransitiveSlots T) :
    Set.range (positionColumn T l) = Set.range (positionColumn T none) := by
  obtain ⟨σ,hσ,he⟩ := h l
  have h' (w : Option J → ι) : positionColumn T l w = positionColumn T none (w ∘ σ) := by
    funext i
    unfold positionColumn
    rw [← he (Function.update w l i)]
    congr 1
    funext a
    by_cases ha : a = none
    · subst a
      simp [hσ]
    have hs : σ a ≠ l := hσ ▸ σ.injective.ne ha
    simp [ha, hs]
  ext x
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨w ∘ σ, (h' w).symm⟩
  rintro ⟨w,rfl⟩
  exact ⟨w ∘ σ.symm, by rw [h']; simp [Function.comp_def]⟩

theorem peel_support [Fintype ι] [Fintype J] (j : J) (T : Matrix ι (J → ι) K)
    (h : TransitiveSlots T) :
    LinearMap.range (swapFirst (peel j T)).mulVecLin =
      LinearMap.range (peel j T).mulVecLin := by
  rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
  congr 1
  have h₁ : Set.range (peel j T).col = Set.range (positionColumn T none) := by
    ext x
    constructor
    · rintro ⟨b,rfl⟩
      let w := fun a : Option J => a.elim b.1 ((Equiv.piSplitAt j (fun _ => ι)).symm b)
      refine ⟨w, ?_⟩
      rw [peel_column j T, show w ∘ some = (Equiv.piSplitAt j (fun _ => ι)).symm b from rfl,
        Equiv.apply_symm_apply]
    rintro ⟨w,rfl⟩
    exact ⟨_, (peel_column j T w).symm⟩
  rw [h₁, ← position_move T (some j) h]
  ext x
  constructor
  · rintro ⟨b,rfl⟩
    let w := fun a : Option J => a.elim b.1 ((Equiv.piSplitAt j (fun _ => ι)).symm b)
    refine ⟨w, ?_⟩
    rw [peel_second j T]
    congr 2
    funext k
    change (Equiv.piSplitAt j (fun _ => ι)).symm b k.val = _
    simp [Equiv.piSplitAt_symm_apply, k.property]
  rintro ⟨w,rfl⟩
  exact ⟨_, (peel_second j T w).symm⟩

end TensorRigidity.Pencil
