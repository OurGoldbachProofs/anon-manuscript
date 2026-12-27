import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveUnlikelyIntersections.PairingBounds

/-- Localized inputs to the energy argument for constant marks. -/
def FuUpper (d H s E : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 4*d →
    E ≤ (ε + (8*d/ε-2)/s)*(H+5)

def FuLower (d H E : ℝ) : Prop :=
  H/(12*d^2) - 1 ≤ E

noncomputable def threshold (d : ℝ) : ℝ := 12*d^2 + 1
noncomputable def scale (d : ℝ) : ℝ := 12*d^2 * (threshold d + 5)

theorem scale_pos {d : ℝ} (hd : 2 ≤ d) : 0 < scale d := by
  have hp : 0 < d := by linarith
  unfold scale threshold
  positivity

theorem normalize {d H E : ℝ} (hd : 2 ≤ d) (large : threshold d ≤ H)
    (lower : FuLower d H E) : (H+5)/scale d ≤ E := by
  have hp : 0 < d := by linarith
  apply le_trans _ lower
  unfold scale threshold
  unfold threshold at large
  field_simp
  nlinarith only [large, mul_le_mul_of_nonneg_left large (sq_nonneg d)]

theorem large_case {d H s E : ℝ} (hd : 2 ≤ d) (hs : 0 < s)
    (large : threshold d ≤ H) (upper : FuUpper d H s E) (lower : FuLower d H E) :
    s < 32*d*(scale d)^2 := by
  have hp := scale_pos hd
  have hp' : 0 < d := by linarith
  have hH : 0 < H+5 := by unfold threshold at large; nlinarith
  have hk : 1 < scale d := by
    unfold scale threshold
    nlinarith only [hd, sq_nonneg (d^2), sq_nonneg (d-2)]
  have small : 1/(2*scale d) < 4*d := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith only [hd, hk, mul_lt_mul_of_pos_left hk hp']
  have h := (normalize hd large lower).trans (upper _ (by positivity) small)
  rw [div_eq_mul_one_div, mul_comm] at h
  have h' := le_of_mul_le_mul_right h hH
  rw [div_div_eq_mul_div, div_one] at h'
  field_simp at h'
  linarith only [h', hp]

theorem floor_sum_formula (n M k r : ℕ) (eq : n = k*M+r) (hk : 1 ≤ k)
    (hr : r ≤ M) :
    2*M*(M*(k*(k-1)) + 2*k*r) = 2*(n*(n-M)+r*(M-r)) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [eq, show 1+a-1 = a by omega, Nat.add_sub_cancel_left,
    show (1+a)*(r+b)+r-(r+b) = a*(r+b)+r by
      rw [add_mul, one_mul, add_assoc, Nat.add_sub_cancel_left]]
  ring

theorem small_case {d H n m M : ℝ}
    (hd : 2 ≤ d) (hn : 0 < n) (hm : 0 ≤ m) (hM : 0 < M)
    (small : H ≤ threshold d) (logd : Real.log n ≤ m*d)
    (det : 0 ≤ n * Real.log n + n*(d-1)*m*(H+Real.log 8)-n^2/(4*M)) :
    n ≤ 4*M*m*d*(threshold d+4) := by
  have hp : 0 < d := by linarith
  have ht : 0 ≤ threshold d + 3 := by unfold threshold; positivity
  have log8 : Real.log 8 ≤ 3 := by
    rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    norm_num
    linarith
  have haux : n^2/(4*M) ≤ n*m*d*(threshold d+4) := by
    have h₁ := mul_le_mul_of_nonneg_left logd hn.le
    have h₂ := mul_le_mul_of_nonneg_left (add_le_add small log8)
      (show 0 ≤ n*(d-1)*m from mul_nonneg
        (mul_nonneg hn.le (by linarith)) hm)
    have h₃ := mul_nonneg (mul_nonneg hn.le hm) ht
    linarith only [h₁, h₂, h₃, det]
  rw [div_le_iff₀ (by positivity)] at haux
  apply le_of_mul_le_mul_left _ hn
  linarith only [haux]

end EffectiveUnlikelyIntersections.PairingBounds

#print axioms EffectiveUnlikelyIntersections.PairingBounds.scale_pos
#print axioms EffectiveUnlikelyIntersections.PairingBounds.normalize
#print axioms EffectiveUnlikelyIntersections.PairingBounds.large_case
#print axioms EffectiveUnlikelyIntersections.PairingBounds.floor_sum_formula
#print axioms EffectiveUnlikelyIntersections.PairingBounds.small_case
