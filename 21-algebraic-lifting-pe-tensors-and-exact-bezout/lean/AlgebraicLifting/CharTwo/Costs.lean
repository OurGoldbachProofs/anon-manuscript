import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace AlgebraicLifting.CharTwo.Transfer
variable {a b d u n k c q D : ℕ}

/-- A geometric sum estimate after clearing denominators. -/
theorem allowance (a d c : ℕ) (h : d ≤ a) :
    2*c*d*(a+d)^c + (c+1)*a^c*(a+d) ≤ (c+1)*(a+d)^(c+1) := by
  induction c with
  | zero => simp
  | succ c ih =>
    apply Nat.le_of_mul_le_mul_left _ (show 0 < c+1 by omega)
    have h1 := Nat.mul_le_mul_left ((c+2)*a) ih
    have h2 := Nat.mul_le_mul_left (c*d*(a+d)^c)
      (show (c+1)*(a+d) ≤ 2*(c+2)*a by nlinarith)
    simp only [pow_succ] at h1 ⊢
    linarith only [h1,h2]

theorem absorb (ha : a+d = b) (hd : d ≤ a) (hu : u ≤ b)
    (hs : u^2 ≤ 2*d*b) (hc : 0 < c) :
    c*u^(c+1) + (c+1)*a^c*b ≤ (c+1)*b^(c+1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  simp only [Nat.succ_eq_add_one] at *
  have h := allowance a d (m+1) hd
  rw [ha] at h
  refine le_trans (Nat.add_le_add_right ?_ _) h
  calc
    _ = (m+1) * (u^m * u^2) := by ring
    _ ≤ (m+1) * (b^m * (2*d*b)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hu _) hs)
    _ = _ := by ring

theorem degreesFit (hk : 1 ≤ k) (hD : 1 ≤ D) (hc : 0 < c) :
    c*(2*k*D+1)^(c+1) + (c+1)*((k+1+1)*D+1)^c*(2*(k+1)*D+1) ≤
      (c+1)*(2*(k+1)*D+1)^(c+1) := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hD
  rw [hm,hl]
  apply absorb (d := (1+m)*(1+l))
  · ring
  · nlinarith
  · nlinarith
  · simp only [sq]
    ring_nf
    omega
  · exact hc

theorem manyValues (hn : k+1 ≤ n) (he : c = n-(k+1))
    (hc : 0 < c) (h : n.choose (k+1)*b^c < q^c) : (k+1)*b ≤ c*q := by
  have hp : (k+1)^c ≤ c^c*n.choose (k+1) := by
    refine (Nat.pow_le_pow_left (show k+1 ≤ n+1-c by omega) c).trans ?_
    have hh := Nat.pow_sub_le_descFactorial n c
    rw [Nat.descFactorial_eq_factorial_mul_choose, he, Nat.choose_symm hn] at hh
    rw [he]
    exact hh.trans (Nat.mul_le_mul_right _ (Nat.factorial_le_pow _))
  by_contra! hf
  have hh := Nat.pow_le_pow_left hf.le c
  rw [mul_pow, mul_pow] at hh
  exact (Nat.not_lt_of_ge (hh.trans ((Nat.mul_le_mul_right _ hp).trans_eq
    (Nat.mul_assoc _ _ _)))) (Nat.mul_lt_mul_of_pos_left h (pow_pos hc _))

theorem mergeCosts (hn : k+1 ≤ n) (he : c = n-(k+1)) (hb : 0 < b)
    (hq : (k+1)*b ≤ c*q)
    (h : c*u^(c+1) + (c+1)*a^c*b ≤ (c+1)*b^(c+1)) :
    n.choose k*q^k*u^(c+1) + n.choose (k+1)*q^(k+1)*a^c ≤ n.choose (k+1)*q^(k+1)*b^c := by
  have hy : n.choose k*(c+1) = n.choose (k+1)*(k+1) := by
    rw [Nat.choose_succ_right_eq, show n-k = c+1 by omega]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (c+1)*b by positivity)
  rw [mul_add]
  calc
    _ = n.choose k*(c+1)*b*q^k*u^(c+1) + n.choose (k+1)*q^(k+1)*((c+1)*a^c*b) := by ring
    _ ≤ n.choose (k+1)*(c*q)*q^k*u^(c+1) + n.choose (k+1)*q^(k+1)*((c+1)*a^c*b) := by
      rw [hy, Nat.mul_assoc (n.choose (k+1)) (k+1) b]
      gcongr
    _ = n.choose (k+1)*q^(k+1)*(c*u^(c+1)+(c+1)*a^c*b) := by ring
    _ ≤ n.choose (k+1)*q^(k+1)*((c+1)*b^(c+1)) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

end AlgebraicLifting.CharTwo.Transfer
