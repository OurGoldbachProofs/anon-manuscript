import AlgebraicLifting.HStarV7.Decomposition

/-! Prefix discrepancies of the Ehrhart numerator are individual
coefficients of the symmetric parts. The statements use the intrinsic
dimension, including the case of polytopes in a proper affine subspace. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStarV7

open Ehrhart HStar MixedVolume Finset Polynomial
open scoped Pointwise

namespace StapledonPair

variable {d : ℕ} {h a b : ℝ[X]} (H : StapledonPair d h a b)

include H

theorem forward (i : ℕ) : h.coeff (i+1) = a.coeff (i+1) + b.coeff i := by
  rw [H.split,coeff_add,coeff_X_mul]

theorem backward {i : ℕ} (hi : i < d) : h.coeff (d-i) = a.coeff i + b.coeff i := by
  have e := H.forward (d-1-i)
  rw [show d-1-i+1 = d-i by omega,←H.symmetricA.2 i hi.le,
    ←H.symmetricB.2 i (by omega)] at e
  exact e

theorem prefix_gap {k : ℕ} (hk : k < d) :
    ∑ j ∈ range (k+1), h.coeff (d-j) =
      (∑ j ∈ range (k+1), h.coeff j) + b.coeff k := by
  induction k with
  | zero =>
    rw [sum_range_one,sum_range_one,H.backward hk]
    rw [H.split,coeff_add,coeff_X_mul_zero,add_zero]
  | succ k ih =>
    rw [sum_range_succ,sum_range_succ (fun j => h.coeff j),ih (by omega),H.backward hk,
      H.forward k]
    ring

theorem boundary_gap {k : ℕ} (hk : k+1 < d) :
    (∑ j ∈ range k, h.coeff (d-(j+1))) + a.coeff (k+1) =
      (∑ j ∈ range k, h.coeff (j+2)) + a.coeff 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,sum_range_succ (fun j => h.coeff (j+2)),
      H.backward (show k+1 < d by omega),H.forward (k+1)]
    linarith only [ih (by omega)]

theorem lower_sum {k : ℕ} (hk : k < d) :
    ∑ j ∈ range k, h.coeff (j+1) ≤ ∑ j ∈ range k, h.coeff (d-(j+1)) := by
  have e := H.prefix_gap hk
  rw [sum_range_succ',sum_range_succ' (fun j => h.coeff j),
    H.backward (show 0 < d by omega)] at e
  have h0 : h.coeff 0 = a.coeff 0 := by
    rw [H.split,coeff_add,coeff_X_mul_zero,add_zero]
  linarith only [e,h0,H.minB k hk]

theorem upper_sum {k : ℕ} (hk : k+1 < d) :
    ∑ j ∈ range k, h.coeff (d-(j+1)) ≤ ∑ j ∈ range k, h.coeff (j+2) := by
  linarith only [H.boundary_gap hk,H.minA (k+1) (by omega) hk]

theorem prefix_le {k : ℕ} (hk : k ≤ d) :
    ∑ j ∈ range (k+1), h.coeff j ≤ ∑ j ∈ range (k+1), h.coeff (d-j) := by
  rcases hk.eq_or_lt with rfl|hl
  · exact le_of_eq (sum_range_reflect (fun j => h.coeff j) (k+1) |>.symm)
  rw [H.prefix_gap hl]
  obtain ⟨n,hn⟩ := H.naturalB k
  rw [hn]
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

omit H in
theorem as_natural {p : ℝ[X]} (hp : ∀ i, ∃ n : ℕ, p.coeff i = n) :
    ∃ P : ℕ[X], P.map (Nat.castRingHom ℝ) = p := by
  choose n hn using hp
  refine ⟨∑ i ∈ range (p.natDegree+1), C (n i) * X ^ i,?_⟩
  rw [Polynomial.map_sum]
  refine Eq.trans ?_ (as_sum_range_C_mul_X_pow p).symm
  exact sum_congr rfl fun i _ => by
    rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,hn]
    rfl

theorem unique {a' b' : ℝ[X]} (H' : StapledonPair d h a' b')
    (hd : 0 < d) : a = a' ∧ b = b' := by
  have hb : b = b' := by
    ext i
    by_cases hi : i < d
    · exact add_left_cancel ((H.prefix_gap hi).symm.trans (H'.prefix_gap hi))
    rw [coeff_eq_zero_of_natDegree_lt (H.symmetricB.1.trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt (H'.symmetricB.1.trans_lt (by omega))]
  have e := H.split.symm.trans H'.split
  rw [hb] at e
  exact ⟨add_right_cancel e,hb⟩

end StapledonPair

variable {ι : Type} [Fintype ι] {P : Set (ι → ℝ)}

/-- The coefficientwise statement also supplies polynomials over ℕ. -/
theorem stapledon_integral (hp : IntegralHull P) (hi : 0 < count (intrinsicInterior ℝ P) 1) :
    ∃ A B : ℕ[X], StapledonPair (dim P) (hStar P) (A.map (Nat.castRingHom ℝ))
      (B.map (Nat.castRingHom ℝ)) := by
  obtain ⟨a,b,H⟩ := stapledon_decomposition hp hi
  obtain ⟨A,hA⟩ := StapledonPair.as_natural H.naturalA
  obtain ⟨B,hB⟩ := StapledonPair.as_natural H.naturalB
  exact ⟨A,B,by rw [hA,hB]; exact H⟩

/-- Both inequalities for the middle block, together with the two
extreme prefixes. No full-dimensionality hypothesis is needed. -/
theorem stapledon_bounds (hp : IntegralHull P) (hi : 0 < count (intrinsicInterior ℝ P) 1) :
    (∀ k < dim P, ∑ j ∈ range k, (hStar P).coeff (j+1) ≤
      ∑ j ∈ range k, (hStar P).coeff (dim P-(j+1))) ∧
    (∀ k, k+1 < dim P → ∑ j ∈ range k, (hStar P).coeff (dim P-(j+1)) ≤
      ∑ j ∈ range k, (hStar P).coeff (j+2)) ∧
    ∀ k ≤ dim P, ∑ j ∈ range (k+1), (hStar P).coeff j ≤
      ∑ j ∈ range (k+1), (hStar P).coeff (dim P-j) := by
  obtain ⟨_,_,H⟩ := stapledon_decomposition hp hi
  exact ⟨fun _ => H.lower_sum,fun _ => H.upper_sum,fun _ => H.prefix_le⟩

end AlgebraicLifting.HStarV7
