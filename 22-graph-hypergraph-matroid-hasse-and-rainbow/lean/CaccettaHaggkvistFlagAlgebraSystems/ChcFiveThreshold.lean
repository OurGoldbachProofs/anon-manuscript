import CaccettaHaggkvistFlagAlgebraSystems.ChcFivePositive
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveNegative
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveSymTotal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

variable {V : Type} {A : V → V → Prop} {s : Finset V}

theorem five_dense_triangle (ho : Oriented A) (hs : s.Nonempty)
    (hd : Dense Five.p Five.q A s) : Triangle A := by
  by_contra ht
  obtain ⟨t,_,hc⟩ := minimal_dense hs hd
  exact Five.contradiction ho ht hc.1 Five.score Five.negative
    (Finset.sum_nonneg fun _ hx => Finset.sum_nonneg fun y _ =>
      Finset.sum_nonneg fun z _ => Five.local_sum ho ht hc hx y z)

variable [Fintype V] [Nonempty V]

/-- An inclusive five-point bound for all positive finite orders. -/
theorem triangle_342435 (ho : Oriented A)
    (h : ∀ x, 342435 * Fintype.card V ≤ 1000000 * (out A x).card) : Triangle A := by
  apply five_dense_triangle ho Finset.univ_nonempty
  intro x _
  rw [Finset.card_univ]
  change (342435 : ℤ) * (Fintype.card V : ℤ) ≤ 1000000 * ((out A x).card : ℤ)
  exact_mod_cast h x

theorem five_delta (ho : Oriented A)
    (h : 68487 * Fintype.card V ≤ 200000 * delta A) : Triangle A := by
  refine triangle_342435 ho fun x => ?_
  have hd := minOut_delta A x
  omega

theorem five_density (ho : Oriented A) (ht : ¬ Triangle A) :
    200000 * delta A < 68487 * Fintype.card V :=
  lt_of_not_ge fun h => ht (five_delta ho h)

end Chc
