import TensorRigidity.Convolution

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace TensorRigidity.Hamming
open Finset

theorem near_total (a r : ℕ) :
    ball a (r+1) r + a^(r+1) = (a+1)^(r+1) := by
  rw [add_pow, sum_range_succ]
  simp [ball, layer, mul_comm]

theorem bernoulli (a r : ℕ) :
    (a+1)^(r+1) ≤ a^(r+1) + (r+1)*(a+1)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := Nat.pow_le_pow_left (show a ≤ a+1 by omega) (r+1)
    rw [pow_succ _ (r+1), pow_succ a (r+1)]
    rw [pow_succ (a+1) r] at h ih ⊢
    nlinarith only [Nat.mul_le_mul_left (a+1) ih, h]

theorem second_order (a r : ℕ) :
    2*a^(r+2) + 2*(r+2)*(a+1)^(r+1) ≤
      2*(a+1)^(r+2) + (r+2)*(r+1)*(a+1)^r := by
  induction r with
  | zero => simp; nlinarith
  | succ r ih =>
    have h := bernoulli a (r+1)
    simp only [pow_succ] at h ih ⊢
    nlinarith only [Nat.mul_le_mul_left (a+1) ih, h]

/-- Codimension one after the extra-column compression. -/
theorem gap_one {a r N : ℕ} (hr : 1 ≤ r) (ha : r ≤ a)
    (hh : 2*N ≤ (r+1)*(r+2)*(a+1)^(r-1)) : N ≤ ball a (r+1) r := by
  obtain _|r := r
  · omega
  simp only [Nat.succ_sub_one] at hh
  have e := near_total a (r+1)
  have h := second_order a r
  have h' := Nat.mul_le_mul_right (2*(r+2)*(a+1)^r) ha
  rw [pow_succ (a+1) r] at h
  change 2*N ≤ (r+2)*(r+3)*(a+1)^r at hh
  change ball a (r+2) (r+1) + a^(r+2) = (a+1)^(r+2) at e
  change r+1 ≤ a at ha
  nlinarith only [h, h', hh, e]

theorem exp_bound {a r : ℕ} (hr : 1 ≤ r) (ha : r ≤ a) :
    4*(a+1)^r ≤ 11*a^r := by
  have hp : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have h : (((a : ℝ)+1)/a)^r ≤ Real.exp 1 := by
    calc
      _ = (1/(a : ℝ)+1)^r := by rw [add_div, div_self hp.ne', add_comm]
      _ ≤ (Real.exp (1/a))^r :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
      _ = Real.exp (r * (1/(a : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp 1 := by
        rw [Real.exp_le_exp, ← mul_div_assoc, mul_one, div_le_iff₀ hp, one_mul]
        exact_mod_cast ha
  rw [div_pow, div_le_iff₀ (by positivity : 0 < (a : ℝ)^r)] at h
  have he : Real.exp 1 ≤ 11/4 := by linarith only [Real.exp_one_lt_d9]
  have hh := h.trans (mul_le_mul_of_nonneg_right he (by positivity))
  have h' : (4 : ℝ) * (a+1 : ℝ)^r ≤ 11 * (a : ℝ)^r := by linarith only [hh]
  exact_mod_cast h'

theorem base_ratio {a r : ℕ} (hr : 2 ≤ r) (ha : r ≤ a) :
    4*(r+3)*(a+1)^(r-1) ≤ 3*(4*a+r)*a^(r-1) := by
  by_cases h : r ≤ 4
  · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le ha
    interval_cases r <;> norm_num <;> ring_nf <;> omega
  have he := exp_bound (show 1 ≤ r by omega) ha
  apply Nat.le_of_mul_le_mul_right _ (show 0 < a+1 by omega)
  have hb : 11*(r+3)*a ≤ 3*(4*a+r)*(a+1) := by
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ r by omega)
    ring_nf
    omega
  calc
    _ = (r+3)*(4*(a+1)^r) := by
      rw [show (a+1)^r = (a+1)^(r-1)*(a+1) by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
      ring
    _ ≤ (r+3)*(11*a^r) := Nat.mul_le_mul_left _ he
    _ = 11*(r+3)*a*a^(r-1) := by
      rw [show a^r = a^(r-1)*a by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
      ring
    _ ≤ _ := (Nat.mul_le_mul_right (a^(r-1)) hb).trans_eq (by ring)

theorem ratio {a r k : ℕ} (hr : 2 ≤ r) (ha : r ≤ a) (hk : 3 ≤ k) :
    (r+k)*(k+1)*(a+1)^(r-1) ≤ k*((k+1)*a+r)*a^(r-1) := by
  have hb : 3*(4*a+r)*(r+k)*(k+1) ≤ 4*(r+3)*k*((k+1)*a+r) := by
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hk
    obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hr
    ring_nf
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*(r+3) by positivity)
  calc
    _ = 4*(r+3)*(a+1)^(r-1)*((r+k)*(k+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (base_ratio hr ha)
    _ = 3*(4*a+r)*(r+k)*(k+1)*a^(r-1) := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ hb).trans_eq (by ring)

theorem two_layers {a r k : ℕ} (hr : 2 ≤ r) :
    (r+k).choose r * (((k+1)*a+r)*a^(r-1)) + (k+1) ≤
      (ball a (r+k) r)*(k+1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Nat.add_comm 2 j]
  have hl : 1 ≤ ∑ i ∈ range (j+1), layer a (j+2+k) i :=
    le_trans (by simp [layer] : 1 ≤ layer a (j+2+k) 0)
      (single_le_sum (f := layer a (j+2+k)) (fun i _ => Nat.zero_le _)
        (mem_range.mpr (by omega)))
  have he := Nat.choose_succ_right_eq (j+2+k) (j+1)
  rw [show j+2+k-(j+1) = k+1 by omega] at he
  unfold ball
  rw [sum_range_succ, sum_range_succ, add_mul, add_mul]
  unfold layer at *
  rw [show j+2-1 = j+1 by omega, pow_succ a (j+1)]
  have h := Nat.mul_le_mul_right (k+1) hl
  have hh := congrArg (fun x => x * a^(j+1)) he
  nlinarith only [h,hh]

/-- The rectangular compression has multiplicity at least three, so
the arithmetic coefficient is (r+3)/3 rather than (r+2)/2. -/
theorem gap_two {a r N : ℕ} (hr : 2 ≤ r) (ha : r ≤ a)
    (hh : 3*N ≤ (r+3)*((r+2).choose r)*(a+1)^(r-1)+3) :
    N ≤ ball a (r+2) r := by
  have h := base_ratio hr ha
  have h' : (r+3)*(a+1)^(r-1) ≤ (3*a+r)*a^(r-1) := by
    have ht := Nat.mul_le_mul_right (a^(r-1)) (show 3*(4*a+r) ≤ 4*(3*a+r) by omega)
    nlinarith only [h,ht]
  have hb := two_layers (k := 2) (a := a) hr
  nlinarith only [Nat.mul_le_mul_left ((r+2).choose r) h',hh,hb]

theorem gap_many {a r k N : ℕ} (hr : 2 ≤ r) (ha : r ≤ a) (hk : 3 ≤ k)
    (hh : k*N ≤ (r+k)*((r+k).choose r)*(a+1)^(r-1)+k) :
    N ≤ ball a (r+k) r := by
  have h := Nat.mul_le_mul_left ((r+k).choose r) (ratio hr ha hk)
  have hb := Nat.mul_le_mul_left k (two_layers (k := k) (a := a) hr)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < k*(k+1) by positivity)
  nlinarith only [h, hb, Nat.mul_le_mul_right (k+1) hh]

theorem radius_one {a k N : ℕ} (ha : 2 ≤ a) (hk : 1 ≤ k)
    (hh : k*N ≤ (1+k)^2+k) : N ≤ ball a (1+k) 1 := by
  simp [ball, layer, sum_range_succ]
  apply Nat.le_of_mul_le_mul_left _ hk
  nlinarith only [hh,Nat.mul_le_mul_left (k*(1+k)) ha,
    Nat.mul_le_mul_left (1+k) hk]

/-- Simultaneous affine criterion, including the small-dimensional cases. -/
theorem threshold {a r k N : ℕ} (ha : 2 ≤ a) (hr : 1 ≤ r) (hq : r ≤ a) (hk : 1 ≤ k)
    (hone : k = 1 → 2*N ≤ (r+1)*(r+2)*(a+1)^(r-1))
    (htwo : k = 2 → 3*N ≤ (r+3)*((r+2).choose r)*(a+1)^(r-1)+3)
    (hgen : 3 ≤ k ∨ r = 1 → k*N ≤ (r+k)*((r+k).choose r)*(a+1)^(r-1)+k) :
    N ≤ ball a (r+k) r := by
  by_cases he : r = 1
  · subst r
    apply radius_one ha hk
    simpa [pow_two] using hgen (.inr rfl)
  rcases eq_or_lt_of_le hk with h|h
  · subst k
    exact gap_one hr hq (hone rfl)
  rcases eq_or_lt_of_le (show 2 ≤ k by omega) with h|h
  · subst k
    exact gap_two (by omega) hq (htwo rfl)
  exact gap_many (by omega) hq h (hgen (.inl h))

end TensorRigidity.Hamming
