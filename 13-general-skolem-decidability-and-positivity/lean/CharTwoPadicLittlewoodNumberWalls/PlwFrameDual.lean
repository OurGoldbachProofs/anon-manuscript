module

public import CharTwoPadicLittlewoodNumberWalls.PlwFrameInner

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

/-! Normalized cofactors and reversed convolution pairings for the outer frame. -/

namespace Plw

variable {K : Type*} [Field K] {S : ℤ → K} {n : ℤ} {m l : ℕ}

def response (S : ℤ → K) (u : Fin m → K) (x : ℤ) : K :=
  ∑ j, S (x - j.val) * u j

theorem exchange (S : ℤ → K) (u : Fin m → K) (v : Fin l → K) (x : ℤ) :
    (∑ i, u i * response S v (x - i.val)) =
      ∑ j, v j * response S u (x - j.val) := by
  simp only [response, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [sub_right_comm]
  ring

def slab (S : ℤ → K) (m : ℕ) (n : ℤ) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j => S (n + i.val - j.val)

def dualColumn (S : ℤ → K) (m : ℕ) (n : ℤ) (j i : Fin m) : K :=
  (slab S m n).adjugate i j / wall S m n

def firstColumn (S : ℤ → K) (m : ℕ) (n : ℤ) (i : Fin m) : K :=
  dualColumn S m n ⟨0, i.pos⟩ i

def lastColumn (S : ℤ → K) (m : ℕ) (n : ℤ) (i : Fin m) : K :=
  dualColumn S m n ⟨m-1, by have := i.pos; omega⟩ i

theorem sumDivide (f : Fin m → K) (x : K) : (∑ i, f i) / x = ∑ i, f i / x := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

theorem dualResponse (h : wall S m n ≠ 0) (j i : Fin m) :
    response S (dualColumn S m n j) (n + i.val) = if i = j then 1 else 0 := by
  simp only [response, dualColumn, ← mul_div_assoc, ← sumDivide]
  change (slab S m n * (slab S m n).adjugate) i j / wall S m n = _
  rw [Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  change wall S m n * (if i = j then 1 else 0) / wall S m n = _
  split <;> simp [h]

theorem firstResponse (h : wall S m n ≠ 0) (x : ℤ) (hx : n ≤ x) (hx' : x < n + m) :
    response S (firstColumn S m n) x = if x = n then 1 else 0 := by
  have e := dualResponse h ⟨0, by omega⟩ ⟨(x-n).toNat, by omega⟩
  rw [show n + ((⟨(x-n).toNat, by omega⟩ : Fin m).val : ℤ) = x by dsimp; omega] at e
  exact e.trans (if_congr (by rw [Fin.ext_iff]; dsimp; omega) rfl rfl)

theorem lastResponse (h : wall S m n ≠ 0) (x : ℤ) (hx : n ≤ x) (hx' : x < n + m) :
    response S (lastColumn S m n) x = if x+1 = n+m then 1 else 0 := by
  have e := dualResponse h ⟨m-1, by omega⟩ ⟨(x-n).toNat, by omega⟩
  rw [show n + ((⟨(x-n).toNat, by omega⟩ : Fin m).val : ℤ) = x by dsimp; omega] at e
  exact e.trans (if_congr (by rw [Fin.ext_iff]; dsimp; omega) rfl rfl)

theorem dualRow (S : ℤ → K) (m : ℕ) (n : ℤ) (j : Fin m) (x : ℤ) :
    response S (dualColumn S m n j) x =
      ((slab S m n).updateRow j (fun i => S (x-i.val))).det / wall S m n := by
  rw [← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec, ← Matrix.adjugate_transpose]
  simp only [response, dualColumn, ← mul_div_assoc, ← sumDivide, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem firstAfter (S : ℤ → K) (n : ℤ) (hm : 0 < m) :
    response S (firstColumn S m n) (n+m) =
      (-1 : K) ^ (m-1) * wall S m (n+1) / wall S m n := by
  cases m with
  | zero => omega
  | succ d =>
    change response S (dualColumn S (d+1) n 0) _ = _
    rw [dualRow]
    have e := rotateRow (block S (d+1) n)
    have c : (block S (d+1) n).submatrix Fin.succ Fin.castSucc = slab S (d+1) (n+1) := by
      ext i j
      simp [block, slab]
      ring_nf
    rw [c] at e
    change (-1 : K)^d * ((slab S (d+1) n).updateRow 0
      (fun j => S (n + ↑(d+1 : ℕ) - j.val))).det = wall S (d+1) (n+1) at e
    rw [Nat.succ_sub_one, ← e, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]

theorem lastBefore (S : ℤ → K) (n : ℤ) (hm : 0 < m) :
    response S (lastColumn S m n) (n-1) =
      (-1 : K) ^ (m-1) * wall S m (n-1) / wall S m n := by
  cases m with
  | zero => omega
  | succ d =>
    change response S (dualColumn S (d+1) n (Fin.last d)) _ = _
    rw [dualRow]
    let A := slab S (d+1) (n-1)
    have e : (slab S (d+1) n).updateRow (Fin.last d) (fun i => S (n-1-i.val)) =
        A.submatrix (finRotate (d+1)) id := by
      ext i j
      refine Fin.lastCases ?_ (fun k => ?_) i
      · rw [Matrix.updateRow_self, Matrix.submatrix_apply, finRotate_last]
        simp [A, slab]
      · have hk : finRotate (d+1) k.castSucc = k.succ := finRotate_of_lt k.isLt
        rw [Matrix.updateRow_ne (Fin.castSucc_ne_last k), Matrix.submatrix_apply, hk]
        simp [A, slab]
    rw [e, Matrix.det_permute]
    simp [A, slab, wall]

theorem lastValue (S : ℤ → K) (n : ℤ) (m : ℕ) :
    lastColumn S (m+1) n (Fin.last m) = wall S m n / wall S (m+1) n := by
  change (slab S (m+1) n).adjugate (Fin.last m) (Fin.last m) / wall S (m+1) n = _
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last, Fin.val_last, pow_add,
    ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
  rfl

theorem firstValue (S : ℤ → K) (n : ℤ) (m : ℕ) :
    firstColumn S (m+1) n 0 = wall S m n / wall S (m+1) n := by
  change (slab S (m+1) n).adjugate 0 0 / wall S (m+1) n = _
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_zero, Fin.val_zero, Nat.zero_add,
    pow_zero, one_mul]
  unfold wall
  congr 2
  ext i j
  simp [slab]
  ring_nf

end Plw
