module

public import CharTwoPadicLittlewoodNumberWalls.PlwCross

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

/-! A single relation on adjacent columns propagates across a whole run of zeros. -/

namespace Plw

variable {K : Type*} [Field K] {d k : ℕ} {S : ℤ → K} {n : ℤ}

def block (S : ℤ → K) (d : ℕ) (n : ℤ) : Matrix (Fin (d+1)) (Fin (d+1)) K :=
  Matrix.of fun i j => S (n + i.val - j.val)

def relation (S : ℤ → K) (d : ℕ) (n : ℤ) (j : Fin (d+1)) : K :=
  (block S d n).adjugate j 0

def residual (S : ℤ → K) (q : Fin (d+1) → K) (x : ℤ) : K :=
  ∑ j, S (x - j.val) * q j

theorem relation_last (S : ℤ → K) (d : ℕ) (n : ℤ) :
    relation S d n (Fin.last d) = (-1 : K) ^ d * wall S d (n+1) := by
  rw [relation, Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_zero,
    Fin.succAbove_last, Fin.val_zero, Fin.val_last, Nat.zero_add]
  unfold wall
  congr 2
  ext i j
  simp [block]
  ring_nf

theorem residual_initial (S : ℤ → K) (d : ℕ) (n : ℤ) (i : ℕ) (hi : i ≤ d) :
    residual S (relation S d n) (n+i) = if i = 0 then wall S (d+1) n else 0 := by
  let z : Fin (d+1) := ⟨i, by omega⟩
  change (block S d n * (block S d n).adjugate) z 0 = _
  rw [Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hz : z = 0 ↔ i = 0 := Fin.ext_iff
  rw [if_congr hz rfl rfl]
  simp only [mul_ite, mul_one, mul_zero]
  rfl

/-- Insert a relation starting at column b of a larger block and read the
cofactor identity in its last occupied column. -/
theorem shiftedCofactor (S : ℤ → K) (q : Fin (d+1) → K) (x : ℤ) (t b : ℕ)
    (hb : d + b ≤ t) :
    (∑ i : Fin (t+1), (block S t x).adjugate ⟨d+b, by omega⟩ i *
      residual S q (x - b + i.val)) = wall S (t+1) x * q (Fin.last d) := by
  let e : Fin (d+1) → Fin (t+1) := fun j => ⟨j.val+b, by omega⟩
  let A := block S t x
  have mul (j : Fin (d+1)) (i : Fin (t+1)) :
      S (x - b + i.val - j.val) = A i (e j) := by
    simp [A, block, e]
    ring_nf
  simp only [residual, Finset.mul_sum, mul, ← mul_assoc]
  rw [Finset.sum_comm]
  change (∑ j, ∑ i, A.adjugate (e (Fin.last d)) i * A i (e j) * q j) = _
  simp only [← Finset.sum_mul, ← Matrix.mul_apply, Matrix.adjugate_mul, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply]
  have he : Function.Injective e := by
    intro i j hij
    simp [e, Fin.ext_iff] at hij
    exact Fin.ext hij
  simp [he.eq_iff]
  exact Or.inl rfl

/-- The top run starts one step right of (d+1,n). -/
def TopRun (S : ℤ → K) (d : ℕ) (n : ℤ) (k : ℕ) : Prop :=
  ∀ j : ℕ, j < k → wall S (d+1) (n+j+1) = 0 ∧ wall S d (n+j+1) ≠ 0

theorem residual_run (h : TopRun S d n k) (i : ℕ) (hi : 0 < i) (hi' : i ≤ d+k) :
    residual S (relation S d n) (n+i) = 0 := by
  induction k generalizing i with
  | zero =>
    rw [residual_initial S d n i (by omega), ite_eq_right hi.ne']
  | succ k ih =>
    have h' : TopRun S d n k := fun j hj => h j (by omega)
    by_cases hs : i ≤ d+k
    · exact ih h' i hi hs
    have a := shiftedCofactor S (relation S d n) (n+k+1) d 0 le_rfl
    rw [Finset.sum_eq_single (Fin.last d), (h k (by omega)).1, zero_mul] at a
    · have eq : n + (k : ℤ) + 1 - (0 : ℕ) + (Fin.last d).val = n + i := by
        rw [Fin.val_last]
        omega
      rw [eq] at a
      apply (mul_eq_zero.mp a).resolve_left
      change (block S d (n+k+1)).adjugate (Fin.last d) (Fin.last d) ≠ 0
      rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (h k (by omega)).2
    · intro j _ hj
      have jlt : j.val < d := Fin.val_lt_last hj
      rw [show n + (k : ℤ) + 1 - (0 : ℕ) + j.val = n + (↑(k+1+j.val) : ℤ) by omega,
        ih h' _ (by omega) (by omega), mul_zero]
    · simp

theorem topRun_square (h : TopRun S d n k) (i j : ℕ) (hi : i < k) (hj : j < k) :
    wall S (d+i+1) (n+j+1) = 0 := by
  let b := min i j
  have a := shiftedCofactor S (relation S d n) (n+j+1) (d+i) b (by omega)
  have hz (r : Fin (d+i+1)) : residual S (relation S d n)
      (n + (j : ℤ) + 1 - b + r.val) = 0 := by
    rw [show n + (j : ℤ) + 1 - b + r.val = n + (↑(j+1-b+r.val) : ℤ) by omega]
    exact residual_run h _ (by omega) (by omega)
  simp only [hz, mul_zero, Finset.sum_const_zero, relation_last] at a
  refine (mul_eq_zero.mp a.symm).resolve_right (mul_ne_zero
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_)
  simpa using (h 0 (by omega)).2

/-- The shifted relation on the first bottom entry has exactly one residual.
The cofactor at that position gives the corner sign. -/
theorem topRun_corner (h : TopRun S d n k) :
    wall S d (n+1) * wall S (d+k+1) (n+k) =
      (-1 : K) ^ k * wall S (d+1) n * wall S (d+k) (n+k+1) := by
  have a := shiftedCofactor S (relation S d n) (n+k) (d+k) k le_rfl
  rw [Finset.sum_eq_single 0] at a
  · change relation S (d+k) (n+k) (Fin.last (d+k)) *
      residual S (relation S d n) (n+k-k+(0 : Fin (d+k+1)).val) = _ at a
    rw [Fin.val_zero, add_sub_cancel_right, residual_initial S d n 0 (Nat.zero_le _),
      ite_eq_left rfl, relation_last, relation_last, pow_add] at a
    apply mul_left_cancel₀ (pow_ne_zero d (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0)))
    linear_combination -a
  · intro i _ hi
    have ip : 0 < i.val := Fin.pos_of_ne_zero hi
    rw [add_sub_cancel_right, residual_run h _ (by omega) (by omega), mul_zero]
  · simp

end Plw
