module

public import CharTwoPadicLittlewoodNumberWalls.PlwFrameDual

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

/-! The two side cofactors recover the common top minor. -/

namespace Plw

variable {K : Type*} [Field K] {S : ℤ → K} {n : ℤ} {d a b N : ℕ}

def previous (S : ℤ → K) (d : ℕ) (n : ℤ) : K :=
  if d = 0 then 0 else wall S (d-1) n

def VanishesBetween (S : ℤ → K) (q : Fin (d+1) → K) (n : ℤ) (N : ℕ) : Prop :=
  ∀ x : ℤ, n < x → x < n+N → response S q x = 0

theorem annihilate {q : Fin (d+1) → K} (h : VanishesBetween S q n N)
    {m : ℕ} (u : Fin m → K) (x : ℤ) (hx : n + m ≤ x) (hx' : x < n + N) :
    ∑ j, q j * response S u (x - j.val) = 0 := by
  rw [exchange]
  exact Finset.sum_eq_zero fun i _ => by rw [h _ (by omega) (by omega), mul_zero]

theorem coincidence {q : Fin (d+1) → K} (h : VanishesBetween S q n N) (h₀ : q 0 ≠ 0)
    (ht : wall S d (n+a) ≠ 0) (hl : wall S (d+a) n ≠ 0)
    (i : ℕ) (hi : a+i < N) :
    response S (lastColumn S (d+a) n) (n+a+i) =
      response S (lastColumn S d (n+a)) (n+a+i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases e : i < d
    · rw [lastResponse hl _ (by omega) (by omega), lastResponse ht _ (by omega) (by omega),
        show n + ↑(d+a) = n + (a : ℤ) + d by omega]
    have u := annihilate h (lastColumn S (d+a) n) (n+a+i) (by omega) (by omega)
    have w := annihilate h (lastColumn S d (n+a)) (n+a+i) (by omega) (by omega)
    rw [Fin.sum_univ_succ, Fin.val_zero, Nat.cast_zero, sub_zero] at u w
    apply mul_left_cancel₀ h₀
    apply add_right_cancel (b := ∑ j : Fin d, q j.succ *
      response S (lastColumn S (d+a) n) (n+a+i-j.succ.val))
    rw [u, ← w]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show n + (a : ℤ) + i - j.succ.val = n+a+↑(i-j.succ.val) by
          rw [Fin.val_succ]; omega, ih _ (by rw [Fin.val_succ]; omega) (by omega)]

theorem responseSidePair {q : Fin (d+1) → K} (h : VanishesBetween S q n (d+a+b))
    (h₀ : q 0 ≠ 0) (ht : wall S d (n+a) ≠ 0) (hl : wall S (d+a) n ≠ 0)
    (hr : wall S (d+b) (n+↑(a+b)) ≠ 0) :
    (∑ j : Fin (d+b), firstColumn S (d+b) (n+↑(a+b)) j *
      response S (lastColumn S (d+a) n) (n + ↑(d+a+b) - 1 - j.val)) =
      previous S d (n+a) / wall S d (n+a) := by
  have e (j : Fin (d+b)) :
      response S (lastColumn S (d+a) n) (n + ↑(d+a+b) - 1 - j.val) =
        response S (lastColumn S d (n+a)) (n + ↑(d+a+b) - 1 - j.val) := by
    rw [show n + ↑(d+a+b) - 1 - j.val = n + a + (↑(d+b-1-j.val) : ℤ) by omega]
    exact coincidence h h₀ ht hl _ (by omega)
  simp only [e]
  rw [exchange]
  cases d with
  | zero => simp [previous]
  | succ d =>
    rw [Finset.sum_eq_single (Fin.last d), Fin.val_last, lastValue,
      firstResponse hr _ (by omega) (by omega), ite_eq_left (by omega), mul_one]
    · simp [previous]
    · intro j _ hj
      have := Fin.val_lt_last hj
      rw [firstResponse hr _ (by omega) (by omega), ite_eq_right (by omega), mul_zero]
    · simp

/-- A larger normalized column vanishes at its first N arguments. -/
def extensionColumn (S : ℤ → K) (N : ℕ) (x : ℤ) (j : Fin (N+1)) : K :=
  (block S N x).adjugate j (Fin.last N) / wall S N x

theorem extensionLast (h : wall S N n ≠ 0) :
    extensionColumn S N n (Fin.last N) = 1 := by
  rw [extensionColumn, Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last,
    Fin.val_last, pow_add, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
  exact div_self h

theorem extensionResponse (S : ℤ → K) (N : ℕ) (n x : ℤ) (hx : n ≤ x) (hx' : x ≤ n+N) :
    response S (extensionColumn S N n) x =
      if x = n+N then wall S (N+1) n / wall S N n else 0 := by
  let r : Fin (N+1) := ⟨(x-n).toNat, by omega⟩
  have e : x = n+r.val := by dsimp [r]; omega
  rw [e]
  simp only [response, extensionColumn, ← mul_div_assoc, ← sumDivide]
  change (block S N n * (block S N n).adjugate) r (Fin.last N) / wall S N n = _
  rw [Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split
  · rename_i he
    rw [ite_eq_left (by rw [he, Fin.val_last]), mul_one]
    rfl
  · rename_i he
    rw [ite_eq_right (by rw [Fin.ext_iff, Fin.val_last] at he; omega), mul_zero, zero_div]

theorem extensionVanishes (S : ℤ → K) (N : ℕ) (n x : ℤ) (hx : n ≤ x) (hx' : x < n+N) :
    response S (extensionColumn S N n) x = 0 := by
  rw [extensionResponse _ _ _ _ hx hx'.le, ite_eq_right hx'.ne]

theorem sumPrefix {m l : ℕ} (hl : l ≤ m) (u : Fin m → K)
    (hf : ∀ j, l ≤ j.val → u j = 0) :
    (∑ i, u i) = ∑ j : Fin l, u (Fin.castLE hl j) := by
  symm
  refine Fintype.sum_of_injective (Fin.castLE hl) (Fin.castLE_injective _) _ _ ?_ (fun _ => rfl)
  intro i hi
  exact hf i (by
    by_contra! h
    exact hi ⟨⟨i.val, h⟩, rfl⟩)

/-- Truncate paired sums before the common zero tail. Keep the final ordinate separate. -/
theorem combinePrefix {m l : ℕ} (hm : m ≤ N) (hl : l ≤ m)
    (r : Fin (N+1) → K) (v : Fin m → K) (z x : K) (f : ℕ → K)
    (hr : r (Fin.last N) = 1) (hf : ∀ i : ℕ, l ≤ i → i < N → f i = 0) :
    z * (∑ j, r j * f j.val) + x * (∑ j, v j * f j.val) =
      z * f N + ∑ j : Fin l, (z * r ⟨j.val, by omega⟩ + x * v ⟨j.val, by omega⟩) * f j.val := by
  rw [Fin.sum_univ_castSucc, hr, Fin.val_last, one_mul,
    sumPrefix (hl.trans hm) _ (by
      intro j hj
      dsimp at hj ⊢
      rw [hf _ hj j.isLt, mul_zero]),
    sumPrefix hl (fun j => v j * f j.val) (by
      intro j hj
      rw [hf _ hj (by omega), mul_zero])]
  rw [mul_add, add_comm (_ * ∑ _ : Fin l, _), add_assoc, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_mul, mul_assoc, mul_assoc]
  rfl

end Plw
