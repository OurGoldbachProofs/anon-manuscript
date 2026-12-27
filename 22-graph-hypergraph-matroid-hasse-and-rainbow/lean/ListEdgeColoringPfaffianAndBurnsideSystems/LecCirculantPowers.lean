import ListEdgeColoringPfaffianAndBurnsideSystems.LecCirculantIndex

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Circulant


variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [CharP R p]

def moment (w : ZMod p → R) (j : ℕ) : R := ∑ a, w a * ι R p a ^ j

def coeff (w : ZMod p → R) (n k : ℕ) : R :=
  moment w (n + 1 - k) * ↑((n+1).choose k)

theorem coeff_top (w : ZMod p → R) (hw : ∑ a, w a = 0) (n : ℕ) :
    coeff w n (n+1) = 0 := by
  simp [coeff,moment,hw]

theorem coeff_leading (w : ZMod p → R) (n : ℕ) :
    coeff w n n = (↑(n+1 : ℕ) : R) * ∑ a : ZMod p, (a.val : R) * w a := by
  rw [coeff, Nat.choose_succ_self_right, Nat.add_sub_cancel_left, mul_comm]
  simp only [moment, pow_one, cast_val, mul_comm]

theorem expand_power (w : ZMod p → R) (x : R) (n : ℕ) :
    (∑ a : ZMod p, w a * (x + ι R p a) ^ (n+1)) =
      ∑ k ∈ Finset.range (n + 1 + 1), x ^ k * coeff w n k := by
  simp only [add_pow, Finset.mul_sum, coeff, moment, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Finset.sum_congr rfl fun a _ => by ring

theorem power_shift (w : ZMod p → R) (hw : ∑ a, w a = 0) (x : R) (n : ℕ) :
    (∑ a : ZMod p, w a * (x + ι R p a) ^ (n+1)) =
      ∑ k ∈ Finset.range (n+1), x ^ k * coeff w n k := by
  rw [expand_power, Finset.sum_range_succ, coeff_top w hw, mul_zero, add_zero]

def powerTable (w : ZMod p → R) : Matrix (Fin (p-1)) (Fin (p-1)) R :=
  Matrix.of fun k n => if k ≤ n then coeff w n.val k.val else 0

theorem triangular (w : ZMod p → R) : (powerTable w).IsUpperTriangular := by
  intro i j h
  exact ite_eq_right (not_le.mpr h)

theorem power_action (w : ZMod p → R) (hw : ∑ a, w a = 0) (i j : Fin (p-1)) :
    (Matrix.vandermonde (node R p) * powerTable w) i j =
      ∑ a : ZMod p, w a * (node R p i + ι R p a) ^ (j.val+1) := by
  rw [Matrix.mul_apply,power_shift w hw]
  let f (k : ℕ) := if k ≤ j.val then node R p i ^ k * coeff w j.val k else 0
  trans ∑ k : Fin (p-1), f k.val
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.vandermonde_apply,powerTable,Matrix.of_apply,f, Fin.le_def, mul_ite,
      mul_zero]
  rw [Fin.sum_univ_eq_sum_range]
  simp only [f, ← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

end Lec.Circulant

