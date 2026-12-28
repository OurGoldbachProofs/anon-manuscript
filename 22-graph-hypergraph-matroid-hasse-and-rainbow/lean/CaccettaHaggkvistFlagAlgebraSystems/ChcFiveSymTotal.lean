import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveSymSum
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveCoverAll

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Five

variable {V : Type} {A : V → V → Prop} {t : Finset V}

/-- A negative certificate on the 317 representatives forces a negative
total over any nonempty sample space in a triangle-free oriented graph. -/
theorem strict_total (ho : Oriented A) (ht : ¬ Triangle A) (hne : t.Nonempty)
    (s : Score) (hneg : Negative s) : total t (value s A) < 0 := by
  have h : total t (labels (value s A)) < 0 := by
    refine total_neg hne _ fun x y z w u => ?_
    rw [labels_orbit ho]
    exact negative_draw ho ht s hneg x y z w u
  rw [sum_labels] at h
  exact lt_of_not_ge fun hn => (not_lt_of_ge (mul_nonneg (by decide) hn)) h

theorem contradiction (ho : Oriented A) (ht : ¬ Triangle A) (hne : t.Nonempty)
    (s : Score) (hneg : Negative s)
    (hsum : 0 ≤ ∑ x ∈ t, ∑ y ∈ t, ∑ z ∈ t, ∑ w ∈ t, ∑ u ∈ t,
      s (mark A x y) (mark A x z) (mark A x w) (mark A x u)
        (mark A y z) (mark A y w) (mark A y u) (mark A z w) (mark A z u) (mark A w u)) :
    False :=
  (not_lt_of_ge hsum) (strict_total ho ht hne s hneg)

end Chc.Five
