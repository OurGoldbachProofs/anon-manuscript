module
public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace LehmerHedgehogAndHankelSystems

open Finset

noncomputable section

variable {m : ℕ}

/-- The coefficient indices along one term of the Hankel determinant. -/
def hankelIndex (σ : Equiv.Perm (Fin m)) (i : Fin m) : ℕ := (σ i).val + i.val

lemma hankelIndex_neg [NeZero m] (i : Fin m) :
    hankelIndex (Equiv.neg (Fin m)) i = if i = 0 then 0 else m := by
  change (-i).val + i.val = _
  rw [Fin.val_neg]
  split
  · next h => simp [h]
  · exact Nat.sub_add_cancel i.isLt.le

lemma hankelIndex_sum (σ τ : Equiv.Perm (Fin m)) :
    ∑ i, hankelIndex σ i = ∑ i, hankelIndex τ i := by
  unfold hankelIndex
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp σ Fin.val, Equiv.sum_comp τ Fin.val]

lemma hankelIndex_nondvd [NeZero m] {σ : Equiv.Perm (Fin m)}
    (h : σ ≠ Equiv.neg (Fin m)) : ∃ i, ¬m ∣ hankelIndex σ i := by
  by_contra! hd
  apply h
  ext i
  have he : σ i + i = 0 := by
    apply Fin.ext
    rw [Fin.add_def, Fin.val_zero]
    exact Nat.dvd_iff_mod_eq_zero.mp (hd i)
  exact congrArg Fin.val (eq_neg_of_add_eq_zero_left he)

lemma hankel_floor_total [NeZero m] {d : ℕ} (hd : d ∣ m) (σ : Equiv.Perm (Fin m)) :
    d * ∑ i, hankelIndex (Equiv.neg (Fin m)) i / d = ∑ i, hankelIndex σ i := by
  rw [mul_sum, hankelIndex_sum σ (Equiv.neg (Fin m))]
  refine sum_congr rfl fun i _ => Nat.mul_div_cancel' ?_
  rw [hankelIndex_neg]
  split
  · exact dvd_zero d
  · exact hd

lemma hankel_floor_comparison [NeZero m] {d : ℕ} (hd : d ∣ m) (σ : Equiv.Perm (Fin m)) :
    ∑ i, hankelIndex σ i / d ≤ ∑ i, hankelIndex (Equiv.neg (Fin m)) i / d := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_dvd_of_pos hd (NeZero.pos m))
  rw [hankel_floor_total hd σ, mul_sum]
  exact sum_le_sum fun i _ => Nat.mul_div_le _ _

lemma hankel_floor_strict [NeZero m] {σ : Equiv.Perm (Fin m)}
    (h : σ ≠ Equiv.neg (Fin m)) :
    ∑ i, hankelIndex σ i / m < ∑ i, hankelIndex (Equiv.neg (Fin m)) i / m := by
  apply Nat.lt_of_mul_lt_mul_left (a := m)
  rw [hankel_floor_total (dvd_refl _) σ, mul_sum]
  obtain ⟨i, hi⟩ := hankelIndex_nondvd h
  exact sum_lt_sum (fun j _ => Nat.mul_div_le _ _)
    ⟨i, mem_univ _, Nat.mul_div_lt_iff_not_dvd.mpr hi⟩

variable (q : ℕ)

lemma hankel_neg_cost [NeZero m] :
    ∑ i, multiplicity q (hankelIndex (Equiv.neg (Fin m)) i).factorial =
      (m - 1) * multiplicity q m.factorial := by
  rw [← add_sum_erase _ _ (mem_univ (0 : Fin m)), hankelIndex_neg, ite_eq_left rfl,
    Nat.factorial_zero, show multiplicity q 1 = 0 by simp, zero_add]
  have he (i : Fin m) (hi : i ∈ (univ.erase (0 : Fin m))) :
      multiplicity q (hankelIndex (Equiv.neg (Fin m)) i).factorial = multiplicity q m.factorial := by
    rw [hankelIndex_neg, ite_eq_right (mem_erase.mp hi).1]
  rw [sum_congr rfl he, sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
    smul_eq_mul]

variable [hq : Fact q.Prime]

lemma hankel_legendre {r : ℕ} (hm : m = q ^ r) (σ : Equiv.Perm (Fin m)) :
    ∑ i, multiplicity q (hankelIndex σ i).factorial =
      ∑ j ∈ Ico 1 (r + 1), ∑ i, hankelIndex σ i / q ^ j := by
  rw [sum_comm]
  refine sum_congr rfl fun i _ => multiplicity_factorial ?_
  by_cases h : hankelIndex σ i = 0
  · simp [h]
  apply Nat.log_lt_of_lt_pow h
  rw [pow_succ, ← hm]
  have ht := Nat.mul_le_mul_left m hq.out.two_le
  unfold hankelIndex
  omega

/-- Among all permutations, modular negation alone gives maximal total
factorial valuation in dimensions q^r. -/
theorem hankel_unique_factorial_cost [NeZero m] {r : ℕ} (hr : 0 < r)
    (hm : m = q ^ r) {σ : Equiv.Perm (Fin m)} (h : σ ≠ Equiv.neg (Fin m)) :
    ∑ i, multiplicity q (hankelIndex σ i).factorial < (m - 1) * multiplicity q m.factorial := by
  rw [← hankel_neg_cost, hankel_legendre q hm, hankel_legendre q hm]
  refine sum_lt_sum (fun j hj => hankel_floor_comparison ?_ σ) ⟨r, mem_Ico.mpr ⟨hr, r.lt_succ_self⟩, ?_⟩
  · rw [hm]
    exact pow_dvd_pow q (Nat.le_of_lt_succ (mem_Ico.mp hj).2)
  rw [← hm]
  exact hankel_floor_strict h

#print axioms hankelIndex_neg
#print axioms hankelIndex_sum
#print axioms hankelIndex_nondvd
#print axioms hankel_floor_total
#print axioms hankel_floor_comparison
#print axioms hankel_floor_strict
#print axioms hankel_neg_cost
#print axioms hankel_legendre
#print axioms hankel_unique_factorial_cost

end
end LehmerHedgehogAndHankelSystems

