import AlgebraicLifting.StapledonAll.Decomposition

/-! The two prefix comparisons and the minimum of the moving window. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.StapledonAll
open Ehrhart HStar HStarV7 MixedVolume Finset Polynomial
open scoped Pointwise Classical

namespace Pair

variable {d s l : ℕ} {h a b : ℝ[X]} (H : Pair d s l h a b)
include H

theorem prefix_gap {k : ℕ} (hk : k ≤ s) :
    ∑ j ∈ range (k+1), h.coeff (s-j) = (∑ j ∈ range (k+1), h.coeff j) + b.coeff k := by
  induction k with
  | zero =>
    have e := H.discrepancy 0 hk
    rw [sub_mul,one_mul,coeff_sub,coeff_X_mul_zero] at e
    rw [sum_range_one,sum_range_one]
    linarith
  | succ k ih =>
    have e := H.discrepancy (k+1) hk
    rw [sub_mul,one_mul,coeff_sub,coeff_X_mul] at e
    rw [sum_range_succ,sum_range_succ (fun j => h.coeff j),ih (by omega)]
    linarith

theorem boundary_gap {k : ℕ} (hk : k+1 < d) :
    (∑ j ∈ range k, h.coeff (d-(j+1))) + a.coeff (k+1) =
      (∑ j ∈ range k, h.coeff (j+2)) + a.coeff 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,sum_range_succ (fun j => h.coeff (j+2))]
    linarith only [ih (by omega),H.reversal.balance (show k+1 ≤ d by omega)]

theorem window_min {i : ℕ} (hi : 1 ≤ i) (hu : i < d) :
    (uniform l*h).coeff 1 ≤ (uniform l*h).coeff i := by
  rw [H.split,coeff_add,coeff_add,coeff_X_pow_mul',coeff_X_pow_mul']
  refine add_le_add (H.minA _ hi hu) ?_
  have hl := H.pos
  have hs := H.indices
  by_cases h₁ : l = 1
  · subst l
    rw [ite_eq_left (le_refl _),ite_eq_left hi,Nat.sub_self]
    exact H.minB rfl _ (by omega)
  rw [ite_eq_right (by omega)]
  split
  · exact H.naturalB.nonneg _
  exact le_rfl

theorem unique {a' b' : ℝ[X]} (H' : Pair d s l h a' b') : a = a' ∧ b = b' := by
  have hb : b = b' := by
    ext i
    by_cases hi : i ≤ s
    · exact add_left_cancel ((H.prefix_gap hi).symm.trans (H'.prefix_gap hi))
    rw [coeff_eq_zero_of_natDegree_lt (H.symmetricB.1.trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt (H'.symmetricB.1.trans_lt (by omega))]
  have he := H.split.symm.trans H'.split
  rw [hb] at he
  exact ⟨add_right_cancel he,hb⟩

theorem first_bound (hd : 1 ≤ d) : h.coeff d ≤ h.coeff 1 := by
  have he := H.reversal.balance (Nat.zero_le _)
  rw [Nat.sub_zero,H.first] at he
  linarith [H.second hd]

theorem boundary_bound {k : ℕ} (hk : k+1 < d) :
    ∑ j ∈ range k, h.coeff (d-(j+1)) ≤ ∑ j ∈ range k, h.coeff (j+2) := by
  linarith only [H.boundary_gap hk,H.minA (k+1) (by omega) hk]

theorem prefix_bound {k : ℕ} (hk : k ≤ s) :
    ∑ j ∈ range (k+1), h.coeff j ≤ ∑ j ∈ range (k+1), h.coeff (s-j) := by
  rw [H.prefix_gap hk]
  exact le_add_of_nonneg_right (H.naturalB.nonneg _)

theorem window_bound {i : ℕ} (hi : 1 ≤ i) (hu : i < d) :
    ∑ j ∈ range l, padded h (1-(j:ℤ)) ≤ ∑ j ∈ range l, padded h ((i:ℤ)-j) := by
  rw [←convolution,←convolution]
  simpa [padded] using H.window_min hi hu

end Pair

theorem stapledon_inequalities {ι : Type} [Fintype ι] {P : Set (ι → ℝ)}
    (hp : IntegralHull P) (hn : P.Nonempty) :
    let h := hStar P
    let d := dim P
    let s := h.natDegree
    let l := d+1-s
    (1 ≤ d → h.coeff d ≤ h.coeff 1) ∧
    (∀ k, k+1 < d → ∑ j ∈ range k, h.coeff (d-(j+1)) ≤ ∑ j ∈ range k, h.coeff (j+2)) ∧
    (∀ k ≤ s, ∑ j ∈ range (k+1), h.coeff j ≤ ∑ j ∈ range (k+1), h.coeff (s-j)) ∧
    (∀ i, 1 ≤ i → i < d →
      ∑ j ∈ range l, padded h (1-(j:ℤ)) ≤ ∑ j ∈ range l, padded h ((i:ℤ)-j)) := by
  obtain ⟨a,b,H⟩ := decompose hp hn
  exact ⟨H.first_bound,fun _ => H.boundary_bound,fun _ => H.prefix_bound,fun _ => H.window_bound⟩

end AlgebraicLifting.StapledonAll
