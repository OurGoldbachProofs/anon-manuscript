import GraphMatroidUltimateCore.SixCosets
import Mathlib.Algebra.CharP.Two

/-!
An eight-monomial polynomial in the matrix columns and two identities in
characteristic two. A choice `t` moves the old column `i` into slot `t i`.
-/

namespace GraphMatroidUltimate

open Equiv Finset

variable {R : Type*} [CommRing R]

def sixMonomial (B : Matrix (Fin 6) (Fin 6) R) (s : Perm (Fin 6)) : R :=
  ∏ i, B (s i) i

def sixHamilton (B : Matrix (Fin 6) (Fin 6) R) : R :=
  ∑ s ∈ sixPatterns, sixMonomial B s

def sixMove (B : Matrix (Fin 6) (Fin 6) R) (t : Perm (Fin 6)) :
    Matrix (Fin 6) (Fin 6) R := B.submatrix id t.symm

theorem sixMonomial_move (B : Matrix (Fin 6) (Fin 6) R) (s t : Perm (Fin 6)) :
    sixMonomial (sixMove B t) s = sixMonomial B (s * t) := by
  unfold sixMonomial
  rw [← Equiv.prod_comp t (fun i => sixMove B t (s i) i)]
  simp only [sixMove, Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply, Perm.mul_apply]

theorem sixTranslate (C : Finset (Finset (Fin 6))) (g : Perm (Fin 6) → R) (s : Perm (Fin 6)) :
    ∑ t ∈ sixChoices C, g (s * t) =
      ∑ u : Perm (Fin 6), if (sixProjection u).image s.symm ∈ C then g u else 0 := by
  rw [← Finset.sum_filter]
  refine sum_equiv (Equiv.mulLeft s) ?_ (fun _ _ => rfl)
  intro t
  change t ∈ sixChoices C ↔ s * t ∈ _
  simp only [sixChoices, mem_filter, mem_univ, true_and, sixProjection_mul, image_image,
    Equiv.symm_comp_self, image_id]

variable [CharP R 2]

theorem sixOdd_sum {C : Finset (Finset (Fin 6))}
    (hc : ∀ X ∈ sixTriples, sixMultiplicity C X % 2 = 1)
    (g : Perm (Fin 6) → R) :
    ∑ t ∈ sixChoices C, ∑ s ∈ sixPatterns, g (s * t) = ∑ u, g u := by
  rw [sum_comm]
  simp_rw [sixTranslate C g]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_filter, sum_const, nsmul_eq_mul]
  change (sixMultiplicity C (sixProjection u) : R) * g u = g u
  rw [CharP.cast_eq_mod R 2, hc _ (sixProjection_mem u), Nat.cast_one, one_mul]

theorem sixUnsigned_det (B : Matrix (Fin 6) (Fin 6) R) :
    ∑ s, sixMonomial B s = B.det := by
  rw [Matrix.det_apply]
  refine sum_congr rfl fun s _ => ?_
  rcases Int.units_eq_one_or (Perm.sign s) with h | h
  · rw [h, one_smul]
    rfl
  · rw [h, Units.neg_smul, one_smul, CharTwo.neg_eq]
    rfl

theorem sixCover_det {C : Finset (Finset (Fin 6))}
    (hc : ∀ X ∈ sixTriples, sixMultiplicity C X % 2 = 1)
    (B : Matrix (Fin 6) (Fin 6) R) :
    ∑ t ∈ sixChoices C, sixHamilton (sixMove B t) = B.det := by
  simp only [sixHamilton, sixMonomial_move]
  rw [sixOdd_sum hc (sixMonomial B), sixUnsigned_det]

theorem sixIdentity216 (B : Matrix (Fin 6) (Fin 6) R) :
    (sixChoices sixLong).card = 216 ∧ ∑ t ∈ sixChoices sixLong, sixHamilton (sixMove B t) = B.det :=
  ⟨sixChoices_long, sixCover_det sixLong_odd B⟩

theorem sixIdentity144 (B : Matrix (Fin 6) (Fin 6) R) :
    (sixChoices sixShort).card = 144 ∧ ∑ t ∈ sixChoices sixShort, sixHamilton (sixMove B t) = B.det :=
  ⟨sixChoices_short, sixCover_det sixShort_odd B⟩

end GraphMatroidUltimate
