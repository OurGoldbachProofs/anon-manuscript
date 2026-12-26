import AlgebraicLifting.Resultants.Elimination
import AlgebraicLifting.Resultants.Reduced

/-! Degree (1,1,1) and affine linear forms on the underlying three-dimensional vector space. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Resultants

open MvPolynomial Matrix Module

variable {R : Type*} [CommRing R]

def linearDegrees : Fin 3 → ℕ := fun _ => 1

theorem linear_positive (i : Fin 3) : 0 < linearDegrees i := Nat.one_pos

def linearIndex (i : Fin 3) : Rows linearDegrees :=
  ⟨Finsupp.single i 1,by rw [mem_layers,Finsupp.degree_single]; rfl⟩

def linearEquiv : Fin 3 ≃ Rows linearDegrees :=
  Equiv.ofBijective linearIndex ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ e => Finsupp.single_left_injective (by decide : (1 : ℕ) ≠ 0) (congrArg Subtype.val e),
      by rw [rows_card,Fintype.card_fin]; rfl⟩)

theorem linear_tag (i : Fin 3) : tag (linearIndex i) = i := by
  fin_cases i <;> simp [linearIndex,tag,linearDegrees]

def linearCoeff (l : Form R) (i : Fin 3) := l.coeff (Finsupp.single i 1)

theorem linear_submatrix (f : Fin 3 → Form R) :
    (macaulayMatrix linearDegrees f).submatrix linearEquiv linearEquiv =
      (Matrix.of (fun i j => linearCoeff (f i) j))ᵀ := by
  apply Matrix.ext
  intro i j
  change macaulayMatrix _ _ (linearIndex i) (linearIndex j) = linearCoeff (f j) i
  rw [macaulayMatrix,submatrix_apply,id_eq,pivot,fullMatrix_place]
  simp only [removePower,linear_tag]
  simp only [linearIndex,linearDegrees,tsub_self,
    monomial_zero',map_one,mul_one,linearCoeff]

theorem linear_determinant {f : Fin 3 → Form R} (hf : ∀ i, (f i).IsHomogeneous 1) :
    macaulayRes linearDegrees linear_positive f =
      (Matrix.of fun i j => linearCoeff (f i) j).det := by
  have hc : Fintype.card (Relations linearDegrees) = 0 := by
    rw [relations_card linear_positive]
    rfl
  let _ : IsEmpty (Relations linearDegrees) := Fintype.card_eq_zero_iff.mp hc
  have he := det_submatrix_equiv_self linearEquiv (macaulayMatrix linearDegrees f)
  rw [linear_submatrix,det_transpose,macaulay_specialize linear_positive hf,det_isEmpty (A := macaulayMinor linearDegrees f),one_mul] at he
  exact he.symm

theorem linear_eval {l : Form R} (hl : l.IsHomogeneous 1) (x : Fin 3 → R) :
    eval x l = linearCoeff l ⬝ᵥ x := by
  have he : l = ∑ s : Rows linearDegrees, monomial s.val (l.coeff s.val) := by
    change l = expandLayer (fun s : Layer 1 0 => l.coeff s.val)
    rw [expandLayer_clip,clip_hom hl,ite_eq_left (add_zero _)]
  conv_lhs => rw [he,← Equiv.sum_comp linearEquiv,map_sum]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_monomial]
  change _ * (Finsupp.single i (1 : ℕ)).prod _ = _
  rw [Finsupp.prod_single_index,pow_one]
  · rfl
  exact pow_zero _

def lineFunctional (l : Form R) : Dual R (Fin 3 → R) :=
  ∑ i, linearCoeff l i • LinearMap.proj i

theorem lineFunctional_apply {l : Form R} (hl : l.IsHomogeneous 1) (x : Fin 3 → R) :
    lineFunctional l x = eval x l := by
  rw [linear_eval hl]
  simp [lineFunctional,LinearMap.sum_apply,dotProduct]

theorem lineFunctional_ne {l : Form R} (hl : l.IsHomogeneous 1) (hn : l ≠ 0) :
    lineFunctional l ≠ 0 := by
  intro h
  have he (i : Fin 3) : linearCoeff l i = 0 := by
    have hh := lineFunctional_apply hl (Pi.single i 1)
    rw [h, LinearMap.zero_apply, linear_eval hl] at hh
    simpa [dotProduct,Pi.single_apply] using hh.symm
  apply hn
  rw [← homogeneousComponent_eq_self hl]
  have hc : clip 1 0 l = 0 := by
    rw [← expandLayer_clip]
    have hv : (fun s : Layer 1 0 => l.coeff s.val) = 0 := by
      funext s
      obtain ⟨i,rfl⟩ := linearEquiv.surjective s
      exact he i
    rw [hv,expandLayer_zero]
  exact hc

theorem three_lines {K : Type} [Field K] [IsAlgClosed K] {f : Fin 3 → Form K}
    (hf : ∀ i, (f i).IsHomogeneous 1) :
    (Matrix.of fun i j => linearCoeff (f i) j).det = 0 ↔ projectiveZero f := by
  rw [← linear_determinant hf]
  exact macaulay_iff linear_positive hf

end AlgebraicLifting.Resultants
