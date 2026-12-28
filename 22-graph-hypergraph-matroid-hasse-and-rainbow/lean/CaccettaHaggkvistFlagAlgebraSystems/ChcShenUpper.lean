import CaccettaHaggkvistFlagAlgebraSystems.ChcShenTransitive

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-! Every out-neighborhood induces at most d(d−1)/2 arcs. The missing
diagonal provides a strict inequality when the degree is positive. -/

namespace Shen

variable {V : Type} {A : V → V → Prop} {s : Finset V}

theorem complementary_degrees (ho : Oriented A) {x : V} (hx : x ∈ s) :
    ((localOut A s x).card : ℝ) + indeg A s x + 1 ≤ (s.card : ℝ) := by
  classical
  have hd : Disjoint (localOut A s x) (incoming A s x) :=
    Finset.disjoint_left.mpr fun _ h h' => ho (mem_localOut.mp h).2 (mem_localOut.mp h').2
  have hn : x ∉ localOut A s x ∪ incoming A s x := by
    simp [incoming, ho.loopless x]
  have hs : insert x (localOut A s x ∪ incoming A s x) ⊆ s :=
    Finset.insert_subset hx (Finset.union_subset (localOut_subset _ _ _) (localOut_subset _ _ _))
  have hc := Finset.card_le_card hs
  rw [Finset.card_insert_of_notMem hn, Finset.card_union_of_disjoint hd] at hc
  unfold indeg
  exact_mod_cast hc

theorem degree_balance (A : V → V → Prop) (s : Finset V) :
    (∑ x ∈ s, ((localOut A s x).card : ℝ)) = ∑ x ∈ s, indeg A s x := by
  have h := sum_target A s (fun _ => 1)
  simpa only [arcSum, Finset.sum_const, nsmul_eq_mul, mul_one] using h

theorem internal_upper (ho : Oriented A) (s : Finset V) :
    2 * (∑ x ∈ s, ((localOut A s x).card : ℝ)) + s.card ≤ (s.card : ℝ) ^ 2 := by
  have h := Finset.sum_le_sum (fun x hx => complementary_degrees ho (s := s) (x := x) hx)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← degree_balance,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at h
  linarith only [h]

variable [DecidableEq V] {d : ℕ}

theorem triples_upper (ho : Oriented A) (hu : Uniform A s d) :
    2 * triples A s + (s.card : ℝ) * d ≤ (s.card : ℝ) * d ^ 2 := by
  have h : (∑ x ∈ s, (2 * (∑ y ∈ localOut A s x, common A s x y) + (d : ℝ))) ≤
      ∑ _x ∈ s, (d : ℝ) ^ 2 := by
    refine Finset.sum_le_sum fun x hx => ?_
    have h' := internal_upper ho (localOut A s x)
    rw [hu x hx] at h'
    simp only [common_internal]
    exact h'
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at h
  exact h

theorem triples_strict (ho : Oriented A) (hu : Uniform A s d) (hs : s.Nonempty)
    (hd : 0 < d) : 2 * triples A s < (s.card : ℝ) * d ^ 2 := by
  have hp : (0 : ℝ) < (s.card : ℝ) * d :=
    mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hs)) (Nat.cast_pos.mpr hd)
  exact lt_of_lt_of_le (lt_add_of_pos_right _ hp) (triples_upper ho hu)

end Shen

end Chc
