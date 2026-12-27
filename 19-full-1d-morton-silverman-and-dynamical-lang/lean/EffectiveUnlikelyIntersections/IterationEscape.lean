import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveUnlikelyIntersections.IterationEscape

variable {T : Type*}

/-- Finite-step form of the height comparison, valid also for multiplication by two. -/
def StepControl (u : T → ℕ → ℝ) (H : T → ℝ) (d A : ℝ) : Prop :=
  ∀ t n, |u t (n+1) - d * u t n| ≤ (d-1)*A*(H t + 1)

def CanonicalLimit (u : T → ℕ → ℝ) (q : T → ℝ) (d : ℝ) : Prop :=
  ∀ t, Filter.Tendsto (fun n : ℕ => u t n / d^n) Filter.atTop (nhds (q t))

def DegreeWitness (u : T → ℕ → ℝ) (H : T → ℝ) (n : ℕ) (s C : ℝ) : Prop :=
  ∀ t, s * H t ≤ u t n + C

theorem telescope {u : ℕ → ℝ} {d E : ℝ} (hd : 1 < d)
    (step : ∀ j, |u (j+1) - d*u j| ≤ (d-1)*E) (i n : ℕ) :
    |u (i+n) - d^n*u i| ≤ (d^n-1)*E := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, pow_succ]
    calc
      _ = |(u (i+n+1) - d*u (i+n)) + d*(u (i+n) - d^n*u i)| := by
        congr 1
        ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ (d-1)*E + d*((d^n-1)*E) := by
        rw [abs_mul, abs_of_pos (show 0 < d by linarith)]
        exact add_le_add (step _) (mul_le_mul_of_nonneg_left ih (by linarith))
      _ = _ := by ring

theorem comparison {u : T → ℕ → ℝ} {q H : T → ℝ} {d A : ℝ}
    (hd : 1 < d) (step : StepControl u H d A)
    (limit : CanonicalLimit u q d) (t : T) (i : ℕ) :
    |d^i * q t - u t i| ≤ A * (H t + 1) := by
  let E := A * (H t + 1)
  have hd' : 0 < d := by linarith
  have s : ∀ j, |u t (j+1) - d*u t j| ≤ (d-1)*E := by
    intro j
    simpa only [E, mul_assoc] using step t j
  have hE : 0 ≤ E := nonneg_of_mul_nonneg_right
    ((abs_nonneg _).trans (s i)) (sub_pos.mpr hd)
  have shift : Filter.Tendsto (fun n : ℕ => i+n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n => Nat.le_add_left n i) Filter.tendsto_id
  have l := (((limit t).comp shift).const_mul (d^i)).sub_const (u t i)
  apply le_of_tendsto l.abs
  apply Filter.Eventually.of_forall
  intro n
  change |d^i * (u t (i+n) / d^(i+n)) - u t i| ≤ E
  rw [pow_add, show d^i * (u t (i+n) / (d^i*d^n)) - u t i =
      (u t (i+n) - d^n*u t i) / d^n by field_simp]
  rw [abs_div, abs_of_pos (pow_pos hd' n), div_le_iff₀ (pow_pos hd' n)]
  exact (telescope hd s i n).trans (by nlinarith only [hE])

theorem height_cut {u : T → ℕ → ℝ} {q H : T → ℝ} {d A C s : ℝ} {n : ℕ}
    (hd : 1 < d) (step : StepControl u H d A)
    (limit : CanonicalLimit u q d) (w : DegreeWitness u H n s C) (gap : A < s)
    (t : T) (zero : q t = 0) : H t ≤ (A+C) / (s-A) := by
  have h := (abs_le.mp (comparison hd step limit t n)).1
  rw [zero, mul_zero] at h
  apply (le_div_iff₀ (sub_pos.mpr gap)).mpr
  linarith only [w t, h]

theorem square_root_cut {x a b c : ℝ} (ha : 0 < a) (hx : 0 ≤ x)
    (bound : a*x^2 ≤ b*x+c) :
    x ≤ 1 ∨ x ≤ (b + max c 0) / a := by
  by_cases h : x ≤ 1
  · exact Or.inl h
  right
  apply (le_div_iff₀ ha).mpr
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hx (by intro he; linarith))
  have aux := mul_le_mul_of_nonneg_right (le_of_not_ge h) (le_max_right c (0 : ℝ))
  nlinarith only [bound, aux, le_max_left c 0]

end EffectiveUnlikelyIntersections.IterationEscape

#print axioms EffectiveUnlikelyIntersections.IterationEscape.telescope
#print axioms EffectiveUnlikelyIntersections.IterationEscape.comparison
#print axioms EffectiveUnlikelyIntersections.IterationEscape.height_cut
#print axioms EffectiveUnlikelyIntersections.IterationEscape.square_root_cut
