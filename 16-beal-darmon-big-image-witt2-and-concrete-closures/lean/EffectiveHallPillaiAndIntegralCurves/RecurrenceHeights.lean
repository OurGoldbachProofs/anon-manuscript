import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveHallPillaiAndIntegralCurves.RecurrenceHeights

/-- Signs are chosen for u = A α^n + B β^n. -/
def term {K : Type*} [CommRing K] (A B α β : K) (n : ℕ) : K :=
  A*α^n + B*β^n

theorem recurrence {K : Type*} [CommRing K] (A B α β : K) (n : ℕ) :
    term A B α β (n+2) =
      (α+β)*term A B α β (n+1) - α*β*term A B α β n := by
  unfold term
  simp only [pow_succ]
  ring

theorem norm {K : Type*} [CommRing K] (A B α β : K) (n : ℕ) :
    (term A B α β n)^2 - (A*α^n-B*β^n)^2 = 4*A*B*(α*β)^n := by
  unfold term
  rw [mul_pow α β]
  ring

theorem normalizeTerm {K : Type*} [Field K] {A B α β b y : K} {n l : ℕ}
    (hB : B ≠ 0) (hb : β ≠ 0) (eq : term A B α β n = b*y^l) :
    1 - (-A/B)*(α/β)^n = b*y^l/(B*β^n) := by
  rw [← eq, div_pow]
  unfold term
  field_simp
  ring

theorem zeroIndex {K : Type*} [Field K] {A B α β : K} {m n : ℕ}
    (ha : A ≠ 0) (hb : β ≠ 0) (inj : Function.Injective fun i : ℕ => (α/β)^i)
    (hm : term A B α β m = 0) (hn : term A B α β n = 0) : m = n := by
  apply inj
  simp only [div_pow]
  field_simp
  apply mul_left_cancel₀ ha
  unfold term at hm hn
  linear_combination β^n*hm - β^m*hn

/-- The contact is outside the fixed bad places and has multiplicity at least l. -/
theorem indexBound {H W N S C a t : ℝ} {n l : ℕ}
    (hl : 2 ≤ l) (hw : 0 ≤ W) (ht : 0 < t)
    (binomial : 3*H ≤ 4*(N+C))
    (contact : N ≤ S+W)
    (multiple : (l:ℝ)*W ≤ H+Real.log 2)
    (growth : (n:ℝ)*t ≤ H+a) :
    (n:ℝ) ≤ (4*(S+C)+2*Real.log 2+a)/t := by
  have h : (2:ℝ) ≤ l := by exact_mod_cast hl
  rw [le_div_iff₀ ht]
  linarith [mul_le_mul_of_nonneg_right h hw]

theorem exponentBound {A B n t v : ℝ} {l : ℕ}
    (hv : Real.log 2 ≤ v) (power : (l:ℝ)*v ≤ A+n*t+B) :
    (l:ℝ) ≤ (A+n*t+B)/Real.log 2 := by
  rw [le_div_iff₀ (Real.log_pos (by norm_num))]
  exact (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg l)).trans power

end EffectiveHallPillaiAndIntegralCurves.RecurrenceHeights

#print axioms EffectiveHallPillaiAndIntegralCurves.RecurrenceHeights.recurrence
#print axioms EffectiveHallPillaiAndIntegralCurves.RecurrenceHeights.norm
#print axioms EffectiveHallPillaiAndIntegralCurves.RecurrenceHeights.normalizeTerm
#print axioms EffectiveHallPillaiAndIntegralCurves.RecurrenceHeights.zeroIndex
#print axioms EffectiveHallPillaiAndIntegralCurves.RecurrenceHeights.indexBound
#print axioms EffectiveHallPillaiAndIntegralCurves.RecurrenceHeights.exponentBound
