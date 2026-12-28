import CaccettaHaggkvistFlagAlgebraSystems.ChcShenUpper

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-! Summing the local arc inequalities. The head contributes the in-degree
second moment. The two counts of transitive triples cancel except for cT. -/

namespace Shen

variable {V : Type} {A : V → V → Prop} {s : Finset V} {c : ℝ} {d : ℕ}

theorem triples_lower [DecidableEq V] (ho : Oriented A) (ht : ¬ Triangle A)
    (hu : Uniform A s d) (hc : ThinBelow A s c) :
    (s.card : ℝ) * d * (3 * d - (s.card : ℝ)) ≤ c * triples A s := by
  have h :
      arcSum A s (fun x y => indeg A s x + indeg A s y + d + (1 - c) * common A s x y) ≤
      arcSum A s (fun x y => (s.card : ℝ) + common (fun z w => A w z) s x y) :=
    arcSum_le fun _ hx _ hy => arc_bound ho ht hu hc hx hy
  rw [arcSum_add, arcSum_add, arcSum_add, arcSum_mul, source_total hu, arcSum_const hu,
    arcSum_add, arcSum_const hu, common_predecessors] at h
  change (s.card : ℝ) * d ^ 2 + arcSum A s (fun _ y => indeg A s y) + s.card * d * (d : ℝ) +
    (1 - c) * triples A s ≤ (s.card : ℝ) * d * s.card + triples A s at h
  linarith only [h, target_total hu]

/-- Retain the finite correction instead of discarding the missing diagonal. -/
theorem finite_correction (ho : Oriented A) (ht : ¬ Triangle A) (hs : s.Nonempty)
    (hu : Uniform A s d) (hc : ThinBelow A s c) (hd : 0 < d) (hp : 0 ≤ c) :
    (6 - c) * d + c ≤ 2 * (s.card : ℝ) := by
  classical
  have h₁ := triples_lower ho ht hu hc
  have h₂ := mul_le_mul_of_nonneg_left (triples_upper ho hu) hp
  have h₃ : 0 < (s.card : ℝ) * d :=
    mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hs)) (Nat.cast_pos.mpr hd)
  apply le_of_mul_le_mul_left _ h₃
  linarith only [h₁, h₂]

theorem quadratic_obstruction (ho : Oriented A) (ht : ¬ Triangle A) (hs : s.Nonempty)
    (hu : Uniform A s d) (hc : ThinBelow A s c)
    (hd : c * s.card ≤ (d : ℝ)) (hp : 0 < c) (hle : c ≤ 6) :
    0 < c ^ 2 - 6 * c + 2 := by
  have hn : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  have hd' := Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hp hn) hd)
  have h₁ := finite_correction ho ht hs hu hc hd' hp.le
  have h₂ := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hle)
  apply pos_of_mul_pos_left _ hn.le
  linarith only [h₁, h₂, hp]

theorem coefficient_forces_triangle (ho : Oriented A) (hs : s.Nonempty)
    (hd : Reaches A s c) (hp : 0 < c) (hle : c ≤ 6) (hq : c ^ 2 - 6 * c + 2 ≤ 0) :
    Triangle A := by
  by_contra ht
  obtain ⟨_, _, _, _, _, hn, ho', ht', hr, hu, hc⟩ := reduce ho ht hs hd
  exact hq.not_gt (quadratic_obstruction ho' ht' hn hu hc hr hp hle)

end Shen

end Chc
