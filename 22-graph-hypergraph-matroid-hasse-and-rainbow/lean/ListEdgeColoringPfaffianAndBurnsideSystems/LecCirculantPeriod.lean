import ListEdgeColoringPfaffianAndBurnsideSystems.LecCirculant
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Multiplicity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Circulant.Power


variable {n p k : ℕ} [Fact p.Prime] (R : Type) [CommRing R] [CharP R p]

omit [Fact p.Prime] [CharP R p] in
theorem binomial (x y j : ℕ) :
    ((x+y).choose j : R) =
      ∑ a ∈ Finset.range (j+1), (x.choose a : R) * (y.choose (j-a) : R) := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.cast_sum]
  simp only [Nat.cast_mul]

theorem add_period (hn : n = p ^ k) (x j : ℕ) (hj : j < n) :
    ((n+x).choose j : R) = (x.choose j : R) := by
  rw [binomial, Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp
  intro a ha ha₀
  have hal : a < n := lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp ha)) hj
  have h : (n.choose a : R) = 0 := by
    rw [CharP.cast_eq_zero_iff R p]
    rw [hn] at hal ⊢
    exact (Fact.out : p.Prime).dvd_choose_pow ha₀ hal.ne
  rw [h, zero_mul]

theorem cyclic_period (hn : n = p ^ k) {x j : ℕ} (hx : x < 2*n) (hj : j < n) :
    ((x % n).choose j : R) = (x.choose j : R) := by
  by_cases h : x < n
  · rw [Nat.mod_eq_of_lt h]
  rw [Nat.mod_eq_sub_mod (le_of_not_gt h), Nat.mod_eq_of_lt (by omega : x - n < n)]
  exact (add_period R hn (x-n) j hj).symm.trans
    (congrArg (fun a : ℕ => (a.choose j : R)) (by omega))

end Lec.Circulant.Power

