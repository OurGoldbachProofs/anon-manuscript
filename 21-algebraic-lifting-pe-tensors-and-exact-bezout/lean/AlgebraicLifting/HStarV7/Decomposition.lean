import AlgebraicLifting.HStarV7.BoundaryRank
import AlgebraicLifting.HStarV7.Shift

/-! The two symmetric integral polynomials and their coefficient bounds
for a lattice polytope with a relative interior lattice point. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStarV7

open Ehrhart HStar MixedVolume Finset Polynomial
open scoped Pointwise

structure StapledonPair (d : ℕ) (h a b : ℝ[X]) : Prop where
  split : h = a + X * b
  symmetricA : Palindrome a d
  symmetricB : Palindrome b (d-1)
  naturalA : ∀ i, ∃ n : ℕ, a.coeff i = n
  naturalB : ∀ i, ∃ n : ℕ, b.coeff i = n
  first : a.coeff 0 = 1
  second : 1 ≤ d → 1 ≤ a.coeff 1
  minA : ∀ i, 1 ≤ i → i < d → a.coeff 1 ≤ a.coeff i
  minB : ∀ i, i < d → b.coeff 0 ≤ b.coeff i

namespace Estimates
variable {d m : ℕ} {h a : ℝ[X]} (H : Estimates d h a m)
include H

theorem origin : a.coeff 0 = 1 := by
  have e := H.reversal 0 (Nat.zero_le _)
  rw [sub_mul,one_mul,coeff_add,coeff_sub,coeff_X_mul_zero,H.first,Nat.sub_zero,
    coeff_eq_zero_of_natDegree_lt (H.deg.trans_lt (Nat.lt_succ_self _))] at e
  linarith

theorem balance {i : ℕ} (hi : i ≤ d) :
    a.coeff i - a.coeff (i+1) + h.coeff (i+1) = h.coeff (d-i) := by
  have e := H.reversal (i+1) (by omega)
  rw [sub_mul,one_mul,coeff_add,coeff_sub,coeff_X_mul,Nat.add_sub_add_right] at e
  exact e

theorem symmetry : Palindrome a d := by
  refine ⟨H.degA,?_⟩
  intro i hi
  induction i with
  | zero =>
    have e := H.balance (le_refl d)
    rw [Nat.sub_self,H.first,coeff_eq_zero_of_natDegree_lt
      (H.degA.trans_lt (Nat.lt_succ_self _)),coeff_eq_zero_of_natDegree_lt
      (H.deg.trans_lt (Nat.lt_succ_self _))] at e
    rw [H.origin,Nat.sub_zero]
    linarith
  | succ i ih =>
    have e := H.balance (show d-(i+1) ≤ d from Nat.sub_le _ _)
    rw [show d-(i+1)+1 = d-i by omega,show d-(d-(i+1)) = i+1 by omega] at e
    linarith [ih (by omega),H.balance (show i ≤ d by omega)]

theorem decomposition (hd : 1 ≤ d) : StapledonPair d h a (h-a).divX := by
  let b := (h-a).divX
  have hb (i : ℕ) : b.coeff i = h.coeff (i+1) - a.coeff (i+1) := by
    rw [show b = _ from rfl,coeff_divX,coeff_sub]
  have hr (i : ℕ) (hi : i ≤ d) : b.coeff i = h.coeff (d-i) - a.coeff i := by
    rw [hb]
    linarith [H.balance hi]
  have h₀ : b.coeff 0 = m := by
    rw [hr _ (Nat.zero_le _),Nat.sub_zero,H.last,H.origin]
    ring
  have ha : a.coeff 1 + m = h.coeff 1 := by linarith [hb 0]
  have ht (i : ℕ) (hi : d ≤ i) : b.coeff i = 0 := by
    rw [hb,coeff_eq_zero_of_natDegree_lt (H.deg.trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt (H.degA.trans_lt (by omega)),sub_zero]
  refine ⟨?_,H.symmetry,⟨?_,?_⟩,H.integralA,?_,H.origin,?_,?_,?_⟩
  · have e := X_mul_divX_add (h-a)
    rw [coeff_sub,H.first,H.origin,sub_self,map_zero,add_zero] at e
    rw [e,add_sub_cancel]
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    exact fun i hi => ht i (by omega)
  · intro i hi
    change b.coeff i = b.coeff _
    rw [hr _ (by omega),hb,show d-1-i+1 = d-i by omega,H.symmetry.2 i (by omega)]
  · intro i
    change ∃ n : ℕ, b.coeff i = n
    by_cases hi : d ≤ i
    · exact ⟨0,by rw [ht _ hi,Nat.cast_zero]⟩
    obtain ⟨n,hn⟩ := H.integral (i+1)
    obtain ⟨l,hl⟩ := H.integralA (i+1)
    have e : (l : ℝ) ≤ n := by
      rw [←hn,←hl]
      exact (le_add_of_nonneg_right (Nat.cast_nonneg m)).trans
        (H.insertions _ (by omega) (by omega))
    exact ⟨n-l,by rw [hb,hn,hl,Nat.cast_sub (by exact_mod_cast e)]⟩
  · intro _
    linarith [H.lower]
  · intro i hi hi'
    linarith [H.rank i hi hi']
  intro i hi
  change b.coeff _ ≤ b.coeff _
  rw [h₀,hb]
  linarith [H.insertions (i+1) (by omega) hi]

end Estimates

variable {ι : Type} [Fintype ι] {P : Set (ι → ℝ)}

theorem stapledon_decomposition (hp : IntegralHull P)
    (hi : 0 < count (intrinsicInterior ℝ P) 1) :
    ∃ a b, StapledonPair (dim P) (hStar P) a b := by
  have hn := interior_nonempty hi
  rcases Nat.eq_zero_or_pos (dim P) with hd|hd
  · have hg := HStar.degree P
    rw [hd] at hg ⊢
    refine ⟨hStar P,0,by simp,⟨hg,?_⟩,⟨by simp,by simp⟩,
      (relative hp hn).integral,fun _ => ⟨0,by simp⟩,
      HStar.coeff_zero hp hn,by omega,by intros; omega,by simp⟩
    intro i hi
    rw [show i = 0 by omega]
  obtain ⟨Q,hq,_,eq,ht⟩ := tile_chart hp hn
  rw [ht 1 one_pos] at hi
  have : Nonempty (Fin (dim P)) := ⟨⟨0,hd⟩⟩
  obtain ⟨a,ha⟩ := boundary_estimates hq hi
  rw [eq]
  exact ⟨_,_,ha.decomposition hd⟩

end AlgebraicLifting.HStarV7
