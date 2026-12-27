module

public import EffectiveRothLehmerAndPisot.StrassmannDivision

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveRothLehmerAndPisot

noncomputable section
open Filter Topology


variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {a : ℕ → K} {d : ℕ}

lemma strassmann_decrement (ha : Tendsto a atTop (𝓝 0)) (hd : StrassmannIndex a (d+1))
    {r : K} (hr : ‖r‖ ≤ 1) : StrassmannIndex (dividedTail a r) d := by
  have ht : ∀ j > d, ‖dividedTail a r j‖ < ‖a (d+1)‖ := fun j hj ↦
    dividedTail_lt ha hr (fun i hi ↦ hd.right i (by omega))
  have hsmall : ‖dividedTail a r (d+1) * r‖ < ‖a (d+1)‖ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hr).trans_lt (ht _ (by omega))
  have he : ‖dividedTail a r d‖ = ‖a (d+1)‖ := by
    rw [dividedTail_step ha hr, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      hsmall.ne', max_eq_left hsmall.le]
  constructor
  · exact he.symm ▸ hd.positive
  · rw [he]
    exact fun _ ↦ dividedTail_le hr (fun i _ ↦ hd.dominates i)
  · rw [he]
    exact ht

lemma strassmann_no_zero (ha : Tendsto a atTop (𝓝 0)) (hd : StrassmannIndex a 0)
    {x : K} (hx : ‖x‖ ≤ 1) : restrictedValue a x ≠ 0 := by
  have hsmall : ‖dividedTail a x 0 * x‖ < ‖a 0‖ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hx).trans_lt (dividedTail_lt ha hx hd.right)
  rw [restricted_split ha hx]
  change a 0 + dividedTail a x 0 * x ≠ 0
  rw [← norm_pos_iff, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hsmall.ne',
    max_eq_left hsmall.le]
  exact hd.positive

/-- Distinct zeros, including the entire boundary of the disk. -/
theorem strassmann_closed_disk (ha : Tendsto a atTop (𝓝 0)) (hd : StrassmannIndex a d) :
    ∃ Z : Finset K, (∀ x : K, x ∈ Z ↔ ‖x‖ ≤ 1 ∧ restrictedValue a x = 0) ∧ Z.card ≤ d := by
  classical
  induction d generalizing a with
  | zero =>
    refine ⟨∅, fun x ↦ ?_, le_rfl⟩
    simp only [Finset.notMem_empty, false_iff]
    exact fun h ↦ strassmann_no_zero ha hd h.1 h.2
  | succ d ih =>
    by_cases h : ∃ r, ‖r‖ ≤ 1 ∧ restrictedValue a r = 0
    · obtain ⟨r, hr, h0⟩ := h
      obtain ⟨Z, hZ, hcard⟩ := ih (dividedTail_tends ha hr) (strassmann_decrement ha hd hr)
      refine ⟨insert r Z, fun x ↦ ?_, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hcard)⟩
      rw [Finset.mem_insert, hZ]
      by_cases hx : ‖x‖ ≤ 1
      · rw [strassmann_division ha hr h0 hx, mul_eq_zero, sub_eq_zero]
        simp only [hx, true_and]
      · have hne : x ≠ r := by rintro rfl; contradiction
        simp [hx, hne]
    · refine ⟨∅, fun x ↦ ?_, Nat.zero_le _⟩
      simp only [Finset.notMem_empty, false_iff]
      exact fun hx ↦ h ⟨x, hx⟩

/-- A restricted series on the closed disk with an identified nonzero
coefficient and a strict tail certificate. -/
theorem strassmann_tate {f : PowerSeries K} (hf : PowerSeries.IsRestricted 1 f)
    {N k : ℕ} (hk : k ≤ N) (hn : PowerSeries.coeff k f ≠ 0)
    (ht : ∀ j > N, ‖PowerSeries.coeff j f‖ < ‖PowerSeries.coeff k f‖) :
    ∃ d ≤ N, StrassmannIndex (fun j ↦ PowerSeries.coeff j f) d ∧
      ∃ Z : Finset K, (∀ x : K, x ∈ Z ↔ ‖x‖ ≤ 1 ∧
        (∑' j : ℕ, PowerSeries.coeff j f * x^j) = 0) ∧ Z.card ≤ d := by
  obtain ⟨d, hN, hd⟩ := strassmann_prefix (a := fun j ↦ PowerSeries.coeff j f) hk hn ht
  refine ⟨d, hN, hd, strassmann_closed_disk ?_ hd⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [PowerSeries.isRestricted_iff'] using hf

theorem padic_strassmann {p : ℕ} [Fact p.Prime] {f : PowerSeries ℚ_[p]}
    (hf : PowerSeries.IsRestricted 1 f) (hn : f ≠ 0) :
    ∃ d, StrassmannIndex (fun j ↦ PowerSeries.coeff j f) d ∧
      ∃ Z : Finset ℚ_[p], (∀ x : ℚ_[p], x ∈ Z ↔ ‖x‖ ≤ 1 ∧
        (∑' j : ℕ, PowerSeries.coeff j f * x^j) = 0) ∧ Z.card ≤ d := by
  have ha : Tendsto (fun j ↦ PowerSeries.coeff j f) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [PowerSeries.isRestricted_iff'] using hf
  have hne : (fun j ↦ PowerSeries.coeff j f) ≠ 0 := by
    exact fun h ↦ hn ((PowerSeries.forall_coeff_eq_zero _).mp (fun j ↦ congrFun h j))
  obtain ⟨d, hd⟩ := strassmann_index ha hne
  exact ⟨d, hd, strassmann_closed_disk ha hd⟩

/-- The predicate should test the original recurrence by exact arithmetic. -/
def strassmannScan (P : ℕ → Prop) [DecidablePred P] (B : ℕ) : Finset ℕ :=
  (Finset.range (B+1)).filter P

theorem strassmann_scan_correct [CharZero K] (ha : Tendsto a atTop (𝓝 0))
    (hd : StrassmannIndex a d) (P : ℕ → Prop) [DecidablePred P]
    (hinterp : ∀ n, P n ↔ restrictedValue a (n : K) = 0)
    (B : ℕ) (hB : ∀ n, P n → n ≤ B) :
    (∀ n, n ∈ strassmannScan P B ↔ P n) ∧ (strassmannScan P B).card ≤ min d (B+1) := by
  have hm : ∀ n, n ∈ strassmannScan P B ↔ P n := by
    intro n
    rw [strassmannScan, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨And.right, fun hp ↦ ⟨hB n hp, hp⟩⟩
  refine ⟨hm, le_min ?_ ?_⟩
  · obtain ⟨Z, hZ, hcard⟩ := strassmann_closed_disk ha hd
    refine le_trans (Finset.card_le_card_of_injOn (fun n : ℕ ↦ (n : K)) ?_
      Nat.cast_injective.injOn) hcard
    intro n hn
    exact (hZ _).mpr ⟨IsUltrametricDist.norm_natCast_le_one _ _,
      (hinterp n).mp ((hm n).mp hn)⟩
  · exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le

#print axioms strassmann_decrement
#print axioms strassmann_no_zero
#print axioms strassmann_closed_disk
#print axioms strassmann_tate
#print axioms padic_strassmann
#print axioms strassmann_scan_correct

end
end EffectiveRothLehmerAndPisot
