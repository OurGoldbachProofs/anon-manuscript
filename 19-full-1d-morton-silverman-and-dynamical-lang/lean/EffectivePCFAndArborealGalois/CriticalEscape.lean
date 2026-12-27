import Mathlib
import EffectivePCFAndArborealGalois.CriticalDenominators

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectivePCFAndArborealGalois.CriticalEscape

export EffectivePCFAndArborealGalois.CriticalDenominators (critical)
export EffectivePCFAndArborealGalois.CriticalDenominators (PCF)
export EffectivePCFAndArborealGalois.CriticalDenominators (first)
export EffectivePCFAndArborealGalois.CriticalDenominators (step)
export EffectivePCFAndArborealGalois.CriticalDenominators (integral)

variable {d i : ℕ} {c : ℚ}

def Escapes (d : ℕ) (c : ℚ) : Prop :=
  Filter.Tendsto (fun n => |critical d c n|) Filter.atTop Filter.atTop

theorem escape_from (hd : 2 ≤ d) (h : 1 ≤ |critical d c i|)
    (e : |critical d c i| + |c| < |critical d c i| ^ d) : Escapes d c := by
  let u := |critical d c i|
  let δ := u ^ d - u - |c|
  have pos : 0 < δ := by unfold δ u; linarith
  have gain : ∀ n : ℕ, (n : ℚ)*δ + u ≤ |critical d c (n+i)| := by
    intro n
    induction n with
    | zero => simp [u]
    | succ n ih =>
      let v := |critical d c (n+i)|
      have hv : u ≤ v := le_trans (le_add_of_nonneg_left (by positivity)) ih
      have hl : u^d + (v-u) ≤ v^d := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
        rw [hk, pow_succ, pow_succ]
        have hk1 : 1 ≤ u^k := one_le_pow₀ h
        have hk2 := pow_le_pow_left₀ (show 0 ≤ u by exact abs_nonneg _) hv k
        have hv0 : 0 ≤ v := le_trans (abs_nonneg _) hv
        nlinarith
      have ha := abs_sub (critical d c (n+i) ^ d + c) c
      rw [add_sub_cancel_right, abs_pow] at ha
      rw [Nat.succ_add, step, Nat.cast_succ]
      dsimp [v] at hl
      unfold δ at *
      linarith
  apply (Filter.tendsto_add_atTop_iff_nat i).mp
  exact Filter.tendsto_atTop_mono gain (Filter.tendsto_atTop_add_const_right _ u
    (tendsto_natCast_atTop_atTop.atTop_mul_const pos))

theorem escape_radius (hd : 2 ≤ d) (h : 2 < |c|^(d-1)) : Escapes d c := by
  have h1 : 1 < |c| := by
    by_contra! hn
    linarith [pow_le_one₀ (abs_nonneg c) hn (n := d-1)]
  apply escape_from (i := 1) hd
  · simpa [first hd] using h1.le
  · rw [first hd, ← Nat.sub_add_cancel (show 1 ≤ d by omega), pow_succ]
    nlinarith

theorem no_finite {d : ℕ} {c : ℚ} (he : Escapes d c) : ¬PCF d c := by
  intro hf
  obtain ⟨b, hb⟩ := (Set.Finite.image (fun z : ℚ => |z|) hf).bddAbove
  obtain ⟨n, hn⟩ := (he.eventually (Filter.eventually_gt_atTop b)).exists
  exact (not_lt.mpr (hb ⟨_, Set.mem_range_self n, rfl⟩)) hn

theorem integral_radius (hd : 2 ≤ d) (h : PCF d c) :
    |c| ≤ 2 ∧ (3 ≤ d → |c| ≤ 1) := by
  have bound : |c| ^ (d-1) ≤ 2 :=
    le_of_not_gt (fun hh => no_finite (escape_radius hd hh) h)
  have eq := (Rat.den_eq_one_iff c).mp (integral hd h)
  constructor
  · by_contra! ha
    have hl := pow_le_pow_right₀ (show 1 ≤ |c| by linarith) (show 1 ≤ d-1 by omega)
    rw [pow_one] at hl
    linarith
  intro hd3
  by_contra! ha
  have hlo : 2 ≤ |c| := by
    rw [← eq, ← Int.cast_abs] at ha ⊢
    have : (1 : ℤ) < |c.num| := by exact_mod_cast ha
    exact_mod_cast (show (2 : ℤ) ≤ |c.num| by omega)
  have hl := pow_le_pow_right₀ ha.le (show 2 ≤ d-1 by omega)
  nlinarith

theorem second_test (hd : 2 ≤ d) (h : |c| + 1 ≤ |c^d+c|) (ha : 1 ≤ |c|) :
    Escapes d c := by
  have h2 : |c| + 1 ≤ |critical d c 2| := by
    rw [step d c 1, first hd]
    exact h
  apply escape_from (i := 2) hd (by linarith)
  have := pow_le_pow_right₀ (show 1 ≤ |critical d c 2| by linarith) hd
  nlinarith

theorem positive_test (hd : 2 ≤ d) (hc : 1 ≤ c) : Escapes d c := by
  apply second_test hd
  · rw [abs_of_pos (show 0 < c by linarith)]
    exact le_trans (by linarith [one_le_pow₀ hc (n := d)] : c+1 ≤ c^d+c) (le_abs_self _)
  · exact hc.trans (le_abs_self _)

theorem odd_test (hd : 2 ≤ d) (ho : Odd d) : Escapes d (-1) ∧ Escapes d 1 := by
  refine ⟨second_test hd ?_ (by norm_num), positive_test hd le_rfl⟩
  rw [ho.neg_pow]
  norm_num

theorem minus_two_test (hd : 3 ≤ d) : Escapes d (-2) := by
  apply escape_radius (by omega)
  norm_num
  exact lt_of_lt_of_le (by norm_num : (2 : ℚ) < 2^2)
    (pow_le_pow_right₀ (by norm_num) (by omega))

theorem finite_closed (d : ℕ) (c : ℚ) (s : Finset ℚ) (hz : 0 ∈ s)
    (hs : ∀ x ∈ s, x^d+c ∈ s) : PCF d c := by
  apply s.finite_toSet.subset
  rintro _ ⟨n, rfl⟩
  induction n with
  | zero => exact hz
  | succ n ih => rw [step]; exact hs _ ih

theorem even_cycle (hd : 2 ≤ d) (he : Even d) :
    PCF d (-1) ∧ ∀ n, critical d (-1) (n+2) = critical d (-1) n := by
  have h : critical d (-1) 2 = 0 := by
    rw [step d _ 1, first hd, he.neg_pow]
    norm_num
  refine ⟨finite_closed d (-1) {0, -1} (by simp) ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · simp [show d ≠ 0 by omega]
    · rw [he.neg_pow]
      norm_num
  · intro n
    change (fun x : ℚ => x ^ d + -1)^[n+2] 0 = _
    rw [Function.iterate_add_apply, show (fun x : ℚ => x ^ d + -1)^[2] 0 = 0 from h]
    rfl

theorem minus_two_cycle : PCF 2 (-2) := by
  refine finite_closed 2 (-2) {0, -2, 2} (by simp) ?_
  intro x hx
  simp at hx
  rcases hx with rfl | rfl | rfl <;> norm_num

theorem classification (hd : 2 ≤ d) :
    PCF d c ↔ c = 0 ∨ (Even d ∧ c = -1) ∨ (d = 2 ∧ c = -2) := by
  constructor
  · intro hf
    obtain ⟨b, b'⟩ := integral_radius hd hf
    have eq := (Rat.den_eq_one_iff c).mp (integral hd hf)
    have hu : c < 1 := lt_of_not_ge (fun h => no_finite (positive_test hd h) hf)
    have hl := (abs_le.mp b).1
    rw [← eq] at hl hu
    have hu' : c.num < 1 := by exact_mod_cast hu
    have hl' : -2 ≤ c.num := by exact_mod_cast hl
    have hc : c = 0 ∨ c = -1 ∨ c = -2 := by
      rw [← eq]
      exact_mod_cast (show c.num = 0 ∨ c.num = -1 ∨ c.num = -2 by omega)
    rcases hc with h | h | h
    · exact Or.inl h
    · refine Or.inr (Or.inl ⟨?_, h⟩)
      rcases Nat.even_or_odd d with he | ho
      · exact he
      · exact False.elim (no_finite (odd_test hd ho).1 (h ▸ hf))
    · refine Or.inr (Or.inr ⟨?_, h⟩)
      by_contra hn
      have := b' (by omega)
      norm_num [h] at this
  · rintro (rfl | ⟨he, rfl⟩ | ⟨rfl, rfl⟩)
    · exact finite_closed d 0 {0} (by simp) (by simp [show d ≠ 0 by omega])
    · exact (even_cycle hd he).1
    · exact minus_two_cycle

end EffectivePCFAndArborealGalois.CriticalEscape

#print axioms EffectivePCFAndArborealGalois.CriticalEscape.escape_from
#print axioms EffectivePCFAndArborealGalois.CriticalEscape.escape_radius
#print axioms EffectivePCFAndArborealGalois.CriticalEscape.no_finite
#print axioms EffectivePCFAndArborealGalois.CriticalEscape.integral_radius
#print axioms EffectivePCFAndArborealGalois.CriticalEscape.second_test
#print axioms EffectivePCFAndArborealGalois.CriticalEscape.positive_test
#print axioms EffectivePCFAndArborealGalois.CriticalEscape.odd_test
#print axioms EffectivePCFAndArborealGalois.CriticalEscape.minus_two_test
#print axioms EffectivePCFAndArborealGalois.CriticalEscape.finite_closed
#print axioms EffectivePCFAndArborealGalois.CriticalEscape.even_cycle
#print axioms EffectivePCFAndArborealGalois.CriticalEscape.minus_two_cycle
#print axioms EffectivePCFAndArborealGalois.CriticalEscape.classification
