module
public import BooleanFourierAndSunflowers.CubeDuality

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BooleanFourierAndSunflowers.Cube
open Finset
variable {n : ℕ}

def diff (i : Fin n) (f : Signal n) (x : Point n) := (f x - f (flip i x))/2
def inf (f : Signal n) (i : Fin n) := mass (diff i f)
def total (f : Signal n) := ∑ i, inf f i
def Signed (f : Signal n) := ∀ x, f x = 1 ∨ f x = -1

theorem signed_mass {f : Signal n} (h : Signed f) : mass f = 1 := by
  rw [← avg_const (n := n) 1]
  apply avg_congr
  intro x
  rcases h x with e|e <;> norm_num [e]

theorem diff_values {f : Signal n} (h : Signed f) (i : Fin n) (x : Point n) :
    diff i f x = 0 ∨ diff i f x = 1 ∨ diff i f x = -1 := by
  rcases h x with e|e <;> rcases h (flip i x) with a|a <;> norm_num [diff,e,a]

theorem inf_le_one {f : Signal n} (h : Signed f) (i : Fin n) : inf f i ≤ 1 := by
  rw [← avg_const (n := n) 1]
  apply avg_mono
  intro x
  rcases diff_values h i x with e|e|e <;> norm_num [e]

theorem inf_pivotal {f : Signal n} (h : Signed f) (i : Fin n) :
    inf f i = avg (fun x => if f x = f (flip i x) then 0 else 1) := by
  apply avg_congr
  intro x
  rcases h x with e|e <;> rcases h (flip i x) with a|a <;> norm_num [diff,e,a]

theorem coef_diff (f : Signal n) (i : Fin n) (s : Index n) :
    coef (diff i f) s = if i ∈ s then coef f s else 0 := by
  have he := avg_flip i (fun x => f (flip i x) * chi s x)
  have hv : coef (diff i f) s =
      2⁻¹ * (coef f s - avg (fun x => f (flip i x) * chi s x)) := by
    unfold coef
    rw [← avg_sub, ← avg_scale]
    exact avg_congr fun x => by unfold diff; ring
  rw [hv, ← he]
  simp only [flip_flip, chi_flip]
  by_cases hs : i ∈ s
  · have e : avg (fun x => f x * -chi s x) = -1 * coef f s := by
      rw [coef, ← avg_scale]
      exact avg_congr fun _ => by ring
    simp only [ite_eq_left hs, e]
    ring
  · simp [hs,coef]

theorem inf_coef (f : Signal n) (i : Fin n) :
    inf f i = ∑ s : Index n, if i ∈ s then coef f s ^ 2 else 0 := by
  rw [inf, parseval]
  exact sum_congr rfl fun s _ => by rw [coef_diff]; split <;> simp

theorem total_coef (f : Signal n) :
    total f = ∑ s : Index n, s.card * (coef f s)^2 := by
  simp only [total, inf_coef]
  rw [sum_comm]
  simp [sum_ite_mem]


def share (f : Signal n) (i : Fin n) :=
  ∑ s : Index n, (coef (diff i f) s)^2 / s.card

theorem variance_share (f : Signal n) : variance f = ∑ i, share f i := by
  simp only [variance, parseval, share]
  rw [sum_comm (s := (univ : Finset (Fin n))), ← sum_erase_add _ _ (mem_univ ∅)]
  rw [coef_empty, add_sub_cancel_right]
  symm
  refine Eq.trans (sum_subset (erase_subset ∅ univ) ?_).symm ?_
  · intro t _ ht
    have e : t = ∅ := by simpa using ht
    simp [e]
  refine sum_congr rfl fun t ht => ?_
  have ht' := card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp ht).1)
  have e (i) : (coef (diff i f) t)^2 / t.card =
      if i ∈ t then (coef f t)^2 / (t.card : ℝ) else 0 := by rw [coef_diff]; split <;> simp
  simp only [e, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  field_simp

theorem share_le (f : Signal n) (i : Fin n) : share f i ≤ inf f i := by
  rw [share, inf, parseval]
  apply sum_le_sum
  intro s _
  rcases Nat.eq_zero_or_pos s.card with h|h
  · simpa [h] using sq_nonneg (coef (diff i f) s)
  · exact div_le_self (sq_nonneg _) (by exact_mod_cast h)

theorem poincare (f : Signal n) : variance f ≤ total f := by
  rw [variance_share]
  exact sum_le_sum fun i _ => share_le f i

theorem boolean_moment {f : Signal n} (hf : ∀ x, f x = 0 ∨ f x = 1 ∨ f x = -1) :
    moment f = mass f := by
  apply avg_congr
  intro x
  rcases hf x with e|e|e <;> norm_num [e, Real.zero_rpow]

theorem small_set {f : Signal n} (hf : ∀ x, f x = 0 ∨ f x = 1) (k : ℕ) :
    (∑ s : Index n with s.card = k, coef f s ^ 2) ≤
      3^k * (avg f * Real.sqrt (avg f)) := by
  have he : moment f = avg f := by
    apply avg_congr
    intro x
    rcases hf x with e|e <;> norm_num [e, Real.zero_rpow]
  simpa only [he] using level_bound f k

theorem derivative_dual {f : Signal n} (hf : Signed f) (i : Fin n) :
    (∑ s, coef (diff i f) s ^ 2 / 3^s.card) ≤ inf f i * Real.sqrt (inf f i) := by
  rw [inf, ← boolean_moment (diff_values hf i)]
  exact critical_dual _

end BooleanFourierAndSunflowers.Cube
