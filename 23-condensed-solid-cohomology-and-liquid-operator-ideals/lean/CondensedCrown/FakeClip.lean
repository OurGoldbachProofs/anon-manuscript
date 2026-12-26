import CondensedCrown.CrownExponent

noncomputable section
open Finset Module Submodule
open scoped RealInnerProductSpace Classical
open CondensedAnalytic.OperatorIdeals CondensedAnalytic.OperatorIdeals.C3
namespace CondensedCrown.Clips

variable {E T : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype T] (x y : T → E)
    (Q R : Submodule ℝ E)

def value (i : T) := ‖Q.starProjection (x i)‖ * ‖R.starProjection (y i)‖

lemma nested {U V : Submodule ℝ E} (h : U ≤ V) (a : E) :
    ‖U.orthogonalProjectionOnto a‖ ≤ ‖V.starProjection a‖ := by
  rw [← orthogonalProjectionOnto_starProjection_of_le h]
  exact U.norm_orthogonalProjectionOnto_apply_le _

theorem account (h : ∀ v : E, ∑ i, ⟪x i,v⟫ * ⟪v,y i⟫ = ‖v‖^2)
    (W : Submodule ℝ E) :
    (finrank ℝ W:ℝ) = ∑ i, ⟪W.orthogonalProjectionOnto (x i),W.orthogonalProjectionOnto (y i)⟫ := by
  let e := stdOrthonormalBasis ℝ W
  refine Eq.trans ?_ (sum_congr rfl fun i _ => e.sum_inner_mul_inner (W.orthogonalProjectionOnto (x i)) (W.orthogonalProjectionOnto (y i)))
  rw [sum_comm]
  simp only [inner_orthogonalProjectionOnto_eq_of_mem_left,
    inner_orthogonalProjectionOnto_eq_of_mem_right,h,Submodule.norm_coe,e.orthonormal.1,
    one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

theorem joint (h : ∀ v : E, ∑ i, ⟪x i,v⟫ * ⟪v,y i⟫ = ‖v‖^2) :
    (finrank ℝ (Q ⊓ R : Submodule ℝ E):ℝ) ≤ ∑ i, min 1 (value x y Q R i) := by
  let S := univ.filter fun i => 1 ≤ value x y Q R i
  let V := span ℝ (S.image x : Set E)
  let W := (Q ⊓ R) ⊓ Vᗮ
  have hd : finrank ℝ (Q ⊓ R : Submodule ℝ E) ≤ S.card + finrank ℝ W := by
    have ha : finrank ℝ V ≤ S.card := (finrank_span_finset_le_card _).trans card_image_le
    have hc := V.finrank_add_finrank_orthogonal
    have hs := Submodule.finrank_sup_add_finrank_inf_eq (Q ⊓ R) Vᗮ
    have hh := ((Q ⊓ R) ⊔ Vᗮ : Submodule ℝ E).finrank_le
    unfold W
    omega
  have hh : (S.card:ℝ) = ∑ i, if i ∈ S then (1:ℝ) else 0 := by
    rw [← sum_filter]
    simp
  refine (show (finrank ℝ (Q ⊓ R : Submodule ℝ E):ℝ) ≤ (S.card:ℝ)+finrank ℝ W by
    exact_mod_cast hd).trans ?_
  rw [hh,account x y h W,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hi : i ∈ S ↔ 1 ≤ value x y Q R i := by simp [S]
  by_cases hs : i ∈ S
  · have hu : x i ∈ V := subset_span (mem_image_of_mem _ hs)
    have hl : W ≤ Vᗮ := inf_le_right
    have he : W.orthogonalProjectionOnto (x i) = 0 := by
      rw [← orthogonalProjectionOnto_starProjection_of_le hl,
        starProjection_orthogonal_apply_eq_zero hu,map_zero]
    rw [ite_eq_left hs,min_eq_left (hi.mp hs),he,inner_zero_left,add_zero]
  rw [ite_eq_right hs,zero_add,min_eq_right (le_of_not_ge (mt hi.mpr hs))]
  exact ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans (mul_le_mul
    (nested (inf_le_left.trans inf_le_left : W ≤ Q) _)
    (nested (inf_le_left.trans inf_le_right : W ≤ R) _) (norm_nonneg _) (norm_nonneg _))

end CondensedCrown.Clips
