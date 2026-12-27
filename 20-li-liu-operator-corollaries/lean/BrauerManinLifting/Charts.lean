import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BrauerManinLifting
namespace Charts

/-- Partial norm data for the first two valuation layers at 2.
A multiple of four is deliberately left unconstrained. -/
def allows (a : ZMod 8) (e : ZMod 2) : Prop :=
  (a = 1 ∨ a = 2 ∨ a = 5 → e = 0) ∧ (a = 3 ∨ a = 6 ∨ a = 7 → e = 1)

def primitive (u v : ZMod 8) := u^2 = 1 ∨ v^2 = 1

theorem classic_two (m u v : ZMod 8) (e : ZMod 2) (h : m = 1)
    (pr : primitive u v) (a : allows (3*m*v^2-u^2) e)
    (b : allows (u^2-2*m*v^2) e) : e = 1 := by
  subst m
  unfold allows at a b
  unfold primitive at pr
  revert u v e
  decide

theorem constant_two (m u v : ZMod 8) (e : ZMod 2) (h : m = 1)
    (pr : primitive u v) (a : allows (17*m*v^2-u^2) e)
    (b : allows (u^2+17*m*v^2) e) : e = 0 := by
  subst m
  unfold allows at a b
  unfold primitive at pr
  revert u v e
  decide

theorem two_points :
    allows (3-0) 1 ∧ allows (0-2) 1 ∧
    allows (2-0) 0 ∧ allows (0+2) 0 ∧ allows (2-4) 1 ∧ allows (4+2) 1 := by
  unfold allows
  decide

/-- The unramified unit test works on both charts, even when one
factor vanishes. It uses the gap, not separability of the reduction. -/
theorem good {K : Type} [Field K] (a b u v : K) (e : ZMod 2)
    (gap : a+b ≠ 0) (pr : u ≠ 0 ∨ v ≠ 0)
    (A : a*v^2-u^2 ≠ 0 → e = 0) (B : u^2+b*v^2 ≠ 0 → e = 0) : e = 0 := by
  by_contra he
  have x := not_not.mp (mt A he)
  have y := not_not.mp (mt B he)
  have z : (a+b)*v^2 = 0 := by linear_combination x+y
  have hv := (mul_eq_zero.mp z).resolve_left gap
  have hu : u^2 = 0 := by rw [← sub_eq_zero.mp x,hv,mul_zero]
  exact pr.elim (fun h => pow_ne_zero 2 h hu) (fun h => pow_ne_zero 2 h hv)

/-- Normalized residue in a ramified chart. M is the norm of the
quadratic generator. A norm test is only used on nonzero residues. -/
theorem center {R K : Type} [CommRing R] [Field K] (red : R →+* K)
    (M b u v : R) (e : ZMod 2) (hM : red M = 0)
    (pr : red u ≠ 0 ∨ red v ≠ 0) (divisible : red u = 0 → M ∣ u)
    (sq : ∃ s : K, s ≠ 0 ∧ red b = s^2)
    (norm : ∀ x : R, (u^2+b*M*v^2 = x ∨ u^2+b*M*v^2 = M*x) →
      ∀ s : K, s ≠ 0 → red x = s^2 → e = 0) : e = 0 := by
  by_cases hu : red u = 0
  · obtain ⟨w,hw⟩ := divisible hu
    obtain ⟨s,hs,hb⟩ := sq
    apply norm (M*w^2 + b*v^2) (.inr (by rw [hw]; ring)) (s*red v)
      (mul_ne_zero hs (pr.resolve_left (not_not.mpr hu)))
    simp [hM,hb,mul_pow]
  exact norm _ (.inl rfl) _ hu (by simp [hM])

theorem classic_real (m u v : ℝ) (hm : 0 < m) (pr : u ≠ 0 ∨ v ≠ 0)
    (sol : 0 ≤ (3*m*v^2-u^2)*(u^2-2*m*v^2)) :
    0 ≤ 3*m*v^2-u^2 ∧ 0 ≤ u^2-2*m*v^2 := by
  rcases mul_nonneg_iff.mp sol with h | ⟨a,b⟩
  · exact h
  have hv : v = 0 := by
    by_contra ne
    linarith only [a,b,mul_pos hm (sq_pos_of_ne_zero ne)]
  subst v
  simp at b
  exact False.elim ((pr.resolve_right (by simp)) (by nlinarith [sq_nonneg u]))

theorem real_empty (u v : ℝ) (pr : u ≠ 0 ∨ v ≠ 0) :
    -(u^2+v^2)*(u^2+2*v^2) < 0 := by
  rcases pr with h|h <;> apply mul_neg_of_neg_of_pos <;> first | apply neg_lt_zero.mpr; positivity | positivity

theorem rational_points (m : ℤ) :
    (17*m)^2+m*0^2 = (17*m-0^2)*(0^2+17*m) ∧
    2^2+m*0^2 = (2-0^2)*(0^2+2) := by constructor <;> ring

/-- The right hand side at infinity and on the dyadic chart at zero. -/
theorem local_values (m : ℤ) :
    (3*m*0^2-1^2)*(1^2-2*m*0^2) = -1 ∧
    (3*m*1^2-0^2)*(0^2-2*m*1^2) = -6*m^2 ∧
    (3*m*3^2-(5:ℤ)^2*m)*(5^2*m-2*m*3^2) = 14*m^2 := by
  constructor
  · ring
  constructor <;> ring

/-- Two quadratic covers, with a separate point estimate for each twist. -/
theorem both_signs (p : ℕ) (large : 23 ≤ p) (count : ZMod 2 → ℕ)
    (bad : ZMod 2 → ℕ) (loss : ∀ e, bad e ≤ 12)
    (weil : ∀ e, (p:ℝ)+1-2*Real.sqrt p ≤ count e) :
    ∀ e, bad e < count e := by
  intro e
  have hp : (23:ℝ) ≤ p := by exact_mod_cast large
  have hg : (p:ℝ) - 11 > 2*Real.sqrt p := by
    nlinarith only [hp, Real.sq_sqrt (Nat.cast_nonneg p),
      mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hp),Real.sqrt_nonneg (p:ℝ)]
  exact lt_of_le_of_lt (loss e) (show 12 < count e by
    exact_mod_cast (show (12:ℝ) < count e by linarith [weil e]))

theorem moving_example :
    ((3-1^2 : ZMod 17) = 6^2 ∧ (1^2-2 : ZMod 17) = 4^2) ∧
    (∀ x : ZMod 17, x^2 ≠ 3-3^2 ∧ x^2 ≠ 3^2-2) := by decide

end Charts

end BrauerManinLifting
