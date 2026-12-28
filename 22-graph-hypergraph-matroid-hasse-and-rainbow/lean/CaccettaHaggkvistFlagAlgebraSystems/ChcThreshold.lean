import CaccettaHaggkvistFlagAlgebraSystems.ChcComplete
import CaccettaHaggkvistFlagAlgebraSystems.ChcSymmetry

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

variable {V : Type} {A : V → V → Prop} {s : Finset V}

theorem total_negative (ho : Oriented A) (ht : ¬ Triangle A) (hs : s.Nonempty) :
    total s (value A) < 0 := by
  have hn : total s (labels (value A)) < 0 := by
    apply total_neg hs
    intro x y z w
    rw [labels_orbit ho]
    exact checked_all _ _ _ _ _ _ (valid_draw ho ht x y z w)
  rw [sum_labels] at hn
  linarith only [hn]

theorem dense_triangle (ho : Oriented A) (hs : s.Nonempty) (hd : Dense num den A s) : Triangle A := by
  by_contra ht
  obtain ⟨t,_,hc⟩ := minimal_dense hs hd
  exact (total_negative ho ht hc.1).not_ge (total_nonneg ho ht hc)

variable [Fintype V] [Nonempty V]

/-- Finite, with no size restriction and an inclusive threshold. -/
theorem triangle_346048 (ho : Oriented A)
    (h : ∀ x, 346048 * Fintype.card V ≤ 1000000 * (out A x).card) : Triangle A := by
  apply dense_triangle ho Finset.univ_nonempty
  intro x _
  rw [Finset.card_univ]
  change (346048 : ℤ) * (Fintype.card V : ℤ) ≤ 1000000 * ((out A x).card : ℤ)
  exact_mod_cast h x

theorem triangle_delta (ho : Oriented A)
    (h : 5407 * Fintype.card V ≤ 15625 * delta A) : Triangle A := by
  refine triangle_346048 ho fun x => ?_
  have hd := minOut_delta A x
  omega

theorem triangle_free_density (ho : Oriented A) (ht : ¬ Triangle A) :
    15625 * delta A < 5407 * Fintype.card V :=
  lt_of_not_ge fun h => ht (triangle_delta ho h)

end Chc
