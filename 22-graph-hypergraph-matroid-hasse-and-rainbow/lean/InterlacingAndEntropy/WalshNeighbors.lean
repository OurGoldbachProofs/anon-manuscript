module
public import InterlacingAndEntropy.HuangOperator
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace InterlacingAndEntropy.Cube

open Finset
variable {n : ℕ}

def signBit (b : Bool) : ℤ := if b then -1 else 1
def walsh (s : Finset (Fin n)) (x : Q n) : ℤ := ∏ i ∈ s, signBit (x i)
def toggle (i : Fin n) (x : Q n) : Q n := Function.update x i (!x i)

theorem sign_neg (b : Bool) : signBit (!b) = -signBit b := by
  cases b <;> simp [signBit]

theorem walsh_unit (s : Finset (Fin n)) (x : Q n) :
    walsh s x = 1 ∨ walsh s x = -1 := by
  unfold walsh
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi]
    rcases ih with h | h <;> rw [h] <;> cases h' : x i <;> simp [signBit]

theorem adjacent_toggle (i : Fin n) (x : Q n) : toggle i x ∈ x.adjacent := by
  refine ⟨i, ?_, fun j hj => ?_⟩
  · simp [toggle]
  · by_contra h
    exact hj (by simp [toggle, h])

theorem walsh_toggle (s : Finset (Fin n)) (x : Q n) (i : Fin n) :
    walsh s (toggle i x) = if i ∈ s then -walsh s x else walsh s x := by
  unfold walsh
  split
  next h =>
    rw [← prod_erase_mul _ _ h, ← prod_erase_mul s (fun j => signBit (x j)) h]
    have e : ∏ j ∈ s.erase i, signBit (toggle i x j) = ∏ j ∈ s.erase i, signBit (x j) :=
      prod_congr rfl fun j hj => by simp [toggle, (mem_erase.mp hj).1]
    rw [e]
    simp [toggle, sign_neg]
  next h =>
    exact prod_congr rfl fun j hj => by
      have : j ≠ i := by rintro rfl; contradiction
      simp [toggle, this]

theorem adjacent_sign {x y : Q n} (h : y ∈ x.adjacent) :
    walsh univ y = -walsh univ x := by
  obtain ⟨i, hi, hu⟩ := h
  have : y = toggle i x := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [toggle]
      cases h₁ : x i <;> cases h₂ : y i <;> simp_all
    · have hx : x j = y j := by by_contra e; exact hj (hu j e)
      simp [toggle, hj, hx]
  rw [this, walsh_toggle, ite_eq_left (mem_univ i)]

theorem unsigned_eigen (s : Finset (Fin n)) (x : Q n) :
    ∑ i, walsh s (toggle i x) = ((n : ℤ) - 2 * s.card) * walsh s x := by
  have h (i : Fin n) : walsh s (toggle i x) =
      walsh s x - (if i ∈ s then 2 * walsh s x else 0) := by
    rw [walsh_toggle]
    split <;> ring
  simp_rw [h, sum_sub_distrib]
  rw [← sum_filter]
  simp
  ring

theorem orthogonal (s t : Finset (Fin n)) (hne : s ≠ t) :
    ∑ x : Q n, walsh s x * walsh t x = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ s ↔ i ∈ t) := by
    by_contra! h
    exact hne (Finset.ext h)
  let e : Equiv.Perm (Q n) := Function.Involutive.toPerm (toggle i) (by
    intro x
    simp [toggle])
  have h := Equiv.sum_comp e (fun x => walsh s x * walsh t x)
  have eq (x : Q n) : walsh s (e x) * walsh t (e x) = -(walsh s x * walsh t x) := by
    change walsh s (toggle i x) * walsh t (toggle i x) = _
    rw [walsh_toggle, walsh_toggle]
    split_ifs <;> simp_all
  simp only [eq, sum_neg_distrib] at h
  omega

theorem parity_balance (m : ℕ) :
    #{x : Q (m+1) | walsh univ x = 1} = 2 ^ m := by
  have h := orthogonal (n := m+1) univ ∅ univ_nonempty.ne_empty
  have he (x : Q (m+1)) : walsh univ x * walsh ∅ x =
      (if walsh univ x = 1 then (2:ℤ) else 0) - 1 := by
    rcases walsh_unit univ x with h | h <;>
      simp [h, show walsh (∅ : Finset (Fin (m+1))) x = 1 by simp [walsh]]
  simp_rw [he, sum_sub_distrib] at h
  rw [← sum_filter, sum_const, sum_const, card_univ, Q.card, pow_succ] at h
  simp only [nsmul_eq_mul, mul_one, Nat.cast_mul, Nat.cast_ofNat] at h
  omega

theorem parity_sharp (x : Q n) (hx : walsh univ x = 1) :
    {y | walsh univ y = 1} ∩ x.adjacent = (∅ : Set (Q n)) := by
  apply Set.eq_empty_of_forall_notMem
  rintro y ⟨hy, ha⟩
  change walsh univ y = 1 at hy
  rw [adjacent_sign ha, hx] at hy
  contradiction

end InterlacingAndEntropy.Cube
