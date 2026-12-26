import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExactOddAsymptotic.Threshold.OverHalf
open Real
noncomputable section

def mass (x y : ℝ) : ℝ := x * log ((x+y)/x) + y * log ((x+y)/y)
def cost (u v : ℝ) : ℝ := mass u (1-v-u) + mass v (2-2*v)
def psi (u v : ℝ) : ℝ := 2 * cost u v / v

theorem tangentTerm {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 < a) (hb : 0 < b) :
    x * log ((x+y)/x) ≤ x * log ((a+b)/a) + (x+y)*a/(a+b) - x := by
  have h := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (show 0 < ((x+y)/x)/((a+b)/a) by positivity)) hx.le
  rw [log_div (by positivity) (by positivity)] at h
  rw [mul_sub, mul_sub, mul_one] at h
  rw [show x * ((x+y)/x / ((a+b)/a)) = (x+y)*a/(a+b) by field_simp] at h
  linarith

theorem tangent {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 < a) (hb : 0 < b) :
    mass x y ≤ x * log ((a+b)/a) + y * log ((a+b)/b) := by
  have h := tangentTerm hy hx hb ha
  rw [add_comm y x, add_comm b a] at h
  have e : (x+y)*a/(a+b) + (x+y)*b/(a+b) = x+y := by
    field_simp
  unfold mass
  linarith [tangentTerm hx hy ha hb]

theorem mass_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 ≤ mass a b :=
  add_nonneg (mul_nonneg ha.le (log_nonneg ((one_le_div ha).mpr (by linarith))))
    (mul_nonneg hb.le (log_nonneg ((one_le_div hb).mpr (by linarith))))

theorem mass_down {a b x y : ℝ} (hb : 0 < b) (hba : b ≤ a)
    (hax : a ≤ x) (hy : 0 < y) (hs : x+y ≤ a+b) : mass x y ≤ mass a b := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  have h := log_le_log (show 0 < (a+b)/a by positivity)
    (div_le_div_of_nonneg_left (by positivity) hb hba)
  apply (tangent (ha.trans_le hax) hy ha hb).trans
  unfold mass
  linarith only [mul_nonneg (sub_nonneg.mpr hax) (sub_nonneg.mpr h),
    mul_nonneg (sub_nonneg.mpr hs) (log_nonneg ((one_le_div hb).mpr
      (show b ≤ a+b by linarith)))]

theorem mass_scaled {b v : ℝ} (hb : 0 < b) (hbv : b ≤ v) (hv : v < 1) :
    b * mass v (2-2*v) ≤ v * mass b (2-2*b) := by
  have hz : 0 < 2-2*b := by linarith
  have h := tangent (hb.trans_le hbv) (show 0 < 2-2*v by linarith) hb hz
  apply (mul_le_mul_of_nonneg_left h hb.le).trans
  unfold mass
  linarith only [mul_nonneg (sub_nonneg.mpr hbv) (log_nonneg ((one_le_div hz).mpr
    (show 2-2*b ≤ b+(2-2*b) by linarith)))]

theorem psi_mono {a b u v : ℝ} (hb : 0 < b) (hbal : 1-b-a ≤ a)
    (hau : a ≤ u) (hbv : b ≤ v) (huv : u+v < 1) : psi u v ≤ psi a b := by
  have hy : 0 < 1-b-a := by linarith
  have ha : 0 < a := hy.trans_le hbal
  have h := mass_down hy hbal hau (show 0 < 1-v-u by linarith)
    (show u+(1-v-u) ≤ a+(1-b-a) by linarith)
  unfold psi cost
  rw [div_le_div_iff₀ (hb.trans_le hbv) hb]
  linarith only [mul_le_mul_of_nonneg_left h hb.le,
    mul_le_mul_of_nonneg_right hbv (mass_nonneg ha hy),
    mass_scaled hb hbv (show v < 1 by linarith)]

theorem mass_digits (i j : ℕ) (hi : 0 < i) (hj : 0 < j) {N : ℝ} (hn : 0 < N) :
    N * mass (i/N) (j/N) =
    log (((i:ℝ)+j)^(i+j)) - log ((i:ℝ)^i) - log ((j:ℝ)^j) := by
  have a : 0 < (i:ℝ) := by exact_mod_cast hi
  have b : 0 < (j:ℝ) := by exact_mod_cast hj
  unfold mass
  rw [← add_div, div_div_div_cancel_right₀ hn.ne', div_div_div_cancel_right₀ hn.ne',
    log_div (by positivity) a.ne', log_div (by positivity) b.ne',
    log_pow, log_pow, log_pow, Nat.cast_add]
  field_simp
  ring

theorem certificate (i j k q : ℕ) (hi : 0 < i) (hj : 0 < j)
    (hk : 0 < k) (hq : 0 < q)
    (test : ((i+j)^(i+j) * (k+2*(i+j))^(k+2*(i+j)))^2 <
      (i^i * j^j * k^k * (2*(i+j))^(2*(i+j)))^2 * q^k) :
    psi ((i:ℝ)/(i+j+k:ℝ)) ((k:ℝ)/(i+j+k:ℝ)) < log q := by
  have a : 0 < (i:ℝ) := by exact_mod_cast hi
  have b : 0 < (j:ℝ) := by exact_mod_cast hj
  have c : 0 < (k:ℝ) := by exact_mod_cast hk
  have f : 0 < (q:ℝ) := by exact_mod_cast hq
  let l := 2*(i+j)
  have hl : 0 < l := by unfold l; positivity
  have e : 0 < (l:ℝ) := by exact_mod_cast hl
  have h : (((i:ℝ)+j)^(i+j) * ((k:ℝ)+l)^(k+l))^2 <
      ((i:ℝ)^i * (j:ℝ)^j * (k:ℝ)^k * (l:ℝ)^l)^2 * (q:ℝ)^k := by
    exact_mod_cast test
  have z := log_lt_log (by positivity) h
  rw [log_pow, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow _ 2, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow (q:ℝ)] at z
  norm_num only [Nat.cast_ofNat] at z
  let N : ℝ := i+j+k
  have hn : 0 < N := by unfold N; positivity
  change 2 * (mass ((i:ℝ)/N) (1-k/N-i/N) + mass (k/N) (2-2*(k/N))) / (k/N) < _
  rw [show 1-(k:ℝ)/N-i/N = j/N by field_simp; unfold N; ring,
      show 2-2*((k:ℝ)/N) = l/N by
        field_simp
        unfold N l
        push_cast
        ring,
      div_div_eq_mul_div, div_lt_iff₀ c]
  linarith only [z, mass_digits i j hi hj hn, mass_digits k l hk hl hn]

end
end ExactOddAsymptotic.Threshold.OverHalf
