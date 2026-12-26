import TwistCompatibility.Elliptic.SharpCounts.EqLines

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TwistCompatibility.Elliptic.SharpCounts
open Matrix Module Finset
open scoped Classical
open TwistCompatibility.Upstream.Frequency
open Boundary.EqNine
variable {K : Type} [Field K] {n : ℕ}

open MvPolynomial

abbrev Triple (K : Type) := Matrix (Fin 3) (Fin 3) K
abbrev Poly (K : Type) [Field K] := MvPolynomial (Fin 3) K

def off (G : Triple K) (i j : Fin 3) : Poly K := X i * C (G i j) + X j * C (G j i)

def cubic (G : Triple K) : Poly K :=
  X 0 * X 1 * X 2 + X 0 * off G 1 2 ^ 2 + X 1 * off G 0 2 ^ 2 + X 2 * off G 0 1 ^ 2

theorem degree_three (G : Triple K) : (cubic G).totalDegree ≤ 3 := by
  have h (i j k : Fin 3) : (X i * off G j k ^ 2).totalDegree ≤ 3 := by
    have e : (off G j k).totalDegree ≤ 1 := by
      apply (totalDegree_add _ _).trans
      exact max_le ((totalDegree_mul _ _).trans (by simp)) ((totalDegree_mul _ _).trans (by simp))
    apply (totalDegree_mul _ _).trans
    have he := totalDegree_pow (off G j k) 2
    rw [totalDegree_X]
    omega
  unfold cubic
  refine (totalDegree_add _ _).trans (max_le ?_ (h _ _ _))
  refine (totalDegree_add _ _).trans (max_le ?_ (h _ _ _))
  refine (totalDegree_add _ _).trans (max_le ?_ (h _ _ _))
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X]
  exact Nat.add_le_add ((totalDegree_mul _ _).trans (by simp : _ ≤ 2)) le_rfl

variable [CharP K 2] (G : Triple K)

theorem diff_square (i : Fin 3) (P : Poly K) : pderiv i (P^2) = 0 := by
  rw [sq,Derivation.leibniz,CharTwo.add_self_eq_zero]

theorem nonzero : cubic G ≠ 0 := by
  have h : pderiv 2 (pderiv 1 (pderiv 0 (cubic G))) = 1 := by
    simp only [cubic,map_add,Derivation.leibniz,diff_square,pderiv_X,smul_eq_mul]
    simp
  intro e
  simp [e] at h

theorem det_eq (t : Col K 3) : (phase G t).det = eval t (cubic G) := by
  rw [det_fin_three,diag,diag,diag]
  simp [cubic,off,entry,sub_eq_add_neg,CharTwo.neg_eq]
  ring_nf
  grind

theorem singular [Fintype K] :
    (univ.filter fun t => (phase G t).rank ≤ 2).card ≤ 3 * Fintype.card K ^ 2 := by
  have h := schwartz_zippel_totalDegree (nonzero G) univ
  rw [card_univ,div_le_div_iff₀ (by positivity) (by positivity)] at h
  have hu : (Fintype.piFinset fun _ : Fin 3 => (univ : Finset K)) = univ := by ext; simp
  rw [hu] at h
  have hk : (univ.filter fun t => eval t (cubic G) = 0).card * Fintype.card K ≤
      (cubic G).totalDegree * Fintype.card K ^ 3 := by exact_mod_cast h
  rw [pow_succ,← mul_assoc] at hk
  have hb := le_of_mul_le_mul_right hk (by positivity : 0 < Fintype.card K)
  refine (card_le_card ?_).trans (hb.trans (Nat.mul_le_mul_right _ (degree_three G)))
  intro t ht
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [← det_eq]
  by_contra ne
  have e := (mem_filter.mp ht).2
  rw [rank_of_det_ne_zero ne,Fintype.card_fin] at e
  exact absurd e (by decide)

end TwistCompatibility.Elliptic.SharpCounts
