module

public import CharTwoPadicLittlewoodNumberWalls.PlwFramePair

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

/-! Eliminate the two ends of the convolution simultaneously. -/

namespace Plw

variable {K : Type*} [Field K] {S : ℤ → K} {n : ℤ} {d a b N : ℕ}

theorem sideProjection (S : ℤ → K) (q : Fin (d+1) → K)
    (e : N = d+a+b) (hr : wall S (d+b) (n+↑(a+b)) ≠ 0) (i : ℕ) (hi : i < b) :
    (∑ j, firstColumn S (d+b) (n+↑(a+b)) j * response S q (n + N + i - j.val)) =
      if i = 0 then q (Fin.last d) else 0 := by
  rw [exchange, Finset.sum_eq_single (Fin.last d)]
  · rw [Fin.val_last, firstResponse hr _ (by omega) (by omega),
      if_congr (show n + (N : ℤ) + i - d = n + ↑(a+b) ↔ i = 0 by omega) rfl rfl]
    simp [mul_ite]
  · intro j _ hj
    have := Fin.val_lt_last hj
    rw [firstResponse hr _ (by omega) (by omega), ite_eq_right (by omega), mul_zero]
  · simp

theorem sideProportion {q : Fin (d+1) → K} (h : VanishesBetween S q n N)
    (hy : response S q (n+N) ≠ 0)
    (ha : 0 < a) (e : N = d+a+b) (hr : wall S (d+b) (n+↑(a+b)) ≠ 0)
    (hb : wall S N (n+b) ≠ 0) (i : ℕ) (hi : i < b) :
    q (Fin.last d) * extensionColumn S N (n+b) ⟨i, by omega⟩ +
    response S q n * firstColumn S (d+b) (n+↑(a+b)) ⟨i, by omega⟩ = 0 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    let r := extensionColumn S N (n+b)
    let v := firstColumn S (d+b) (n+↑(a+b))
    let f := fun j : ℕ => response S q (n+N+i-j)
    have rf : (∑ j, r j * f j.val) = 0 := by
      unfold f
      rw [exchange]
      exact Finset.sum_eq_zero fun j _ => by
        unfold r
        rw [extensionVanishes _ _ _ _ (by omega) (by omega), mul_zero]
    have vf : (∑ j, v j * f j.val) = if i = 0 then q (Fin.last d) else 0 :=
      sideProjection S q e hr i hi
    have fn : f N = if i = 0 then response S q n else 0 := by
      unfold f
      split
      · congr 1; omega
      · exact h _ (by omega) (by omega)
    have eq := combinePrefix (N := N) (m := d+b) (l := i+1) (by omega) (by omega)
      r v (q (Fin.last d)) (response S q n) f (extensionLast hb)
      (fun j hj hj' => h _ (by omega) (by omega))
    rw [rf, vf, fn, Finset.sum_eq_single (Fin.last i)] at eq
    · have fk : f (Fin.last i).val = response S q (n+N) := by
        unfold f
        rw [Fin.val_last, add_sub_cancel_right]
      rw [fk, mul_zero, zero_add] at eq
      have sw : response S q n * (if i = 0 then q (Fin.last d) else 0) =
          q (Fin.last d) * (if i = 0 then response S q n else 0) := by
        split <;> ring
      rw [sw] at eq
      exact (mul_eq_zero.mp (add_left_cancel ((add_zero _).trans eq)).symm).resolve_right hy
    · intro j _ hj
      have jl := Fin.val_lt_last hj
      unfold r v
      rw [ih j.val jl (by omega), zero_mul]
    · simp

theorem pairedResponse {q : Fin (d+1) → K} (h : VanishesBetween S q n N)
    (h₀ : q 0 ≠ 0) (hy : response S q (n+N) ≠ 0)
    (ha : 0 < a) (hb : 0 < b) (e : N = d+a+b)
    (ht : wall S d (n+a) ≠ 0) (hl : wall S (d+a) n ≠ 0)
    (hr : wall S (d+b) (n+↑(a+b)) ≠ 0) (hd : wall S N (n+b) ≠ 0) :
    q (Fin.last d) * (q 0 * (wall S (N+1) (n+b) / wall S N (n+b))) +
    response S q n *
      (q 0 * response S (firstColumn S (d+b) (n+↑(a+b))) (n+N+b) -
       response S q (n+N) * (previous S d (n+a) / wall S d (n+a))) =
    q (Fin.last d) * (-(response S q (n+N) *
      response S (lastColumn S (d+a) n) (n-1))) := by
  let r := extensionColumn S N (n+b)
  let u := lastColumn S (d+a) n
  let v := firstColumn S (d+b) (n+↑(a+b))
  let f := fun j : ℕ => response S q (n+N+b-j) - response S q (n+N) * response S u (n+N-1-j)
  have rf : (∑ j, r j * f j.val) = q 0 * (wall S (N+1) (n+b) / wall S N (n+b)) := by
    simp only [f, mul_sub, Finset.sum_sub_distrib,
      mul_left_comm (r _) (response S q (n+N)), ← Finset.mul_sum]
    have ru : (∑ j, r j * response S u (n+N-1-j.val)) = 0 := by
      rw [exchange]
      exact Finset.sum_eq_zero fun j _ => by
        unfold r
        rw [extensionVanishes _ _ _ _ (by omega) (by omega), mul_zero]
    rw [ru, mul_zero, sub_zero, exchange, Finset.sum_eq_single 0]
    · unfold r
      rw [Fin.val_zero, Nat.cast_zero, sub_zero, extensionResponse _ _ _ _ (by omega) (by omega),
        ite_eq_left (by omega)]
    · intro j _ hj
      have := Fin.pos_of_ne_zero hj
      unfold r
      rw [extensionVanishes _ _ _ _ (by omega) (by omega), mul_zero]
    · simp
  have vf : (∑ j, v j * f j.val) = q 0 * response S v (n+N+b) -
      response S q (n+N) * (previous S d (n+a) / wall S d (n+a)) := by
    simp only [f, mul_sub, Finset.sum_sub_distrib,
      mul_left_comm (v _) (response S q (n+N)), ← Finset.mul_sum]
    have vu : (∑ j, v j * response S u (n+N-1-j.val)) =
        previous S d (n+a) / wall S d (n+a) := by
      subst N
      exact responseSidePair h h₀ ht hl hr
    rw [vu, exchange, Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      have := Fin.pos_of_ne_zero hj
      unfold v
      rw [firstResponse hr _ (by omega) (by omega), ite_eq_right (by omega), mul_zero]
    · simp
  have fn : f N = -(response S q (n+N) * response S u (n-1)) := by
    unfold f
    rw [h _ (by omega) (by omega), zero_sub, show n + (N : ℤ) - 1 - N = n-1 by omega]
  have hz (j : ℕ) (hj : b ≤ j) (hj' : j < N) : f j = 0 := by
    unfold f u
    rw [lastResponse hl _ (by omega) (by omega)]
    split
    · rw [show n + (N : ℤ) + b - j = n + N by omega, mul_one, sub_self]
    · rw [h _ (by omega) (by omega), mul_zero, sub_self]
  have eq := combinePrefix (N := N) (m := d+b) (l := b) (by omega) (by omega)
    r v (q (Fin.last d)) (response S q n) f (extensionLast hd) hz
  rw [rf, vf, fn, Finset.sum_eq_zero, add_zero] at eq
  · exact eq
  · intro j _
    unfold r v
    rw [sideProportion h hy ha e hr hd j.val j.isLt, zero_mul]

end Plw
