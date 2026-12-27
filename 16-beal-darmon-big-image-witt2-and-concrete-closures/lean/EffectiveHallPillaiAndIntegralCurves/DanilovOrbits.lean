import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveHallPillaiAndIntegralCurves.DanilovOrbits

/-- Positive subsequence obtained by squaring the unit of negative trace. -/
def advance (p : ℕ × ℕ) : ℕ × ℕ :=
  (1730726404001 * p.1 + 941515163776 + 154800875592 * p.2,
   154800875592 * (125 * p.1 + 68) + 1730726404001 * p.2)

def orbit (n : ℕ) : ℕ × ℕ := advance^[n] (10150882, 113490317)

def abscissa (t : ℕ) : ℕ := 3125*t^2 + 3250*t + 844

def ordinate (t v : ℕ) : ℕ := v * (15625*t^2 + 15875*t + 4031)

def errorTerm (t : ℕ) : ℕ := 27 * (2*t + 1)

def conic (p : ℕ × ℕ) : Prop := p.2^2 = 125*p.1^2 + 136*p.1 + 37

theorem orbitNext (n : ℕ) : orbit (n+1) = advance (orbit n) :=
  Function.iterate_succ_apply' advance n _

theorem preserves (p : ℕ × ℕ) (h : conic p) : conic (advance p) := by
  unfold conic at *
  simp only [advance]
  ring_nf
  rw [h]
  ring

theorem invariant (n : ℕ) : conic (orbit n) := by
  induction n with
  | zero => norm_num [orbit, conic]
  | succ n ih =>
    rw [orbitNext]
    exact preserves _ ih

theorem difference (p : ℕ × ℕ) (h : conic p) :
    abscissa p.1 ^ 3 = ordinate p.1 p.2 ^ 2 + errorTerm p.1 := by
  unfold conic at h
  unfold abscissa ordinate errorTerm
  rw [mul_pow, h]
  ring

theorem strictEstimate (t : ℕ) : 0 < errorTerm t ∧ errorTerm t ^ 2 < abscissa t := by
  unfold errorTerm abscissa
  constructor
  · positivity
  · nlinarith [Nat.zero_le (t^2)]

theorem increasing : StrictMono (fun n => abscissa (orbit n).1) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [orbitNext]
  have lt : (orbit n).1 < (advance (orbit n)).1 := by
    simp only [advance]
    omega
  unfold abscissa
  exact Nat.add_lt_add_right (Nat.add_lt_add_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lt.le 2))
    (Nat.mul_lt_mul_of_pos_left lt (by decide))) _

theorem unbounded (n : ℕ) :
    ∃ x y k : ℕ, n < x ∧ x^3 = y^2 + k ∧ 0 < k ∧ k^2 < x := by
  let p := orbit (n+1)
  exact ⟨abscissa p.1, ordinate p.1 p.2, errorTerm p.1,
    increasing.id_le (n+1), difference p (invariant _), strictEstimate _⟩

theorem elkies :
    (5853886516781223 : ℕ)^3 = 447884928428402042307918^2 + 1641843 ∧
    46^2 * 1641843^2 < (5853886516781223 : ℕ) := by norm_num

end EffectiveHallPillaiAndIntegralCurves.DanilovOrbits

#print axioms EffectiveHallPillaiAndIntegralCurves.DanilovOrbits.orbitNext
#print axioms EffectiveHallPillaiAndIntegralCurves.DanilovOrbits.preserves
#print axioms EffectiveHallPillaiAndIntegralCurves.DanilovOrbits.invariant
#print axioms EffectiveHallPillaiAndIntegralCurves.DanilovOrbits.difference
#print axioms EffectiveHallPillaiAndIntegralCurves.DanilovOrbits.strictEstimate
#print axioms EffectiveHallPillaiAndIntegralCurves.DanilovOrbits.increasing
#print axioms EffectiveHallPillaiAndIntegralCurves.DanilovOrbits.unbounded
#print axioms EffectiveHallPillaiAndIntegralCurves.DanilovOrbits.elkies
