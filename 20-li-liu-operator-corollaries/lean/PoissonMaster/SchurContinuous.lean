import PoissonMaster.SchurWeight
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Set
namespace PoissonMaster.Schur

def tailIntegral (a : ℝ → ℝ) (s : ℝ) := ∫ y in s..1, weight a y

theorem tail_anti {a : ℝ → ℝ} (h : Admissible a) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    tailIntegral a y ≤ tailIntegral a x := by
  have hp := intervalIntegral.integral_nonneg (μ := volume) (f := weight a) hxy
    fun z hz => (weight_bounds h z ⟨hx.trans hz.1,hz.2.trans hy⟩).1
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (weight_integrable h hx hxy hy) (weight_integrable h (hx.trans hxy) hy le_rfl)
  unfold tailIntegral
  linarith

theorem tail_simple {a : ℝ → ℝ} (h : Admissible a) {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) :
    tailIntegral a x ≤ (47/200)*(1-x)^2 := by
  have hid : IntervalIntegrable (fun t : ℝ => t) volume x 1 := continuous_id.intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on (f := weight a)
    (g := fun t => (1-t)*(47/100)) hy (weight_integrable h hx hy le_rfl)
    ((intervalIntegrable_const.sub hid).mul_const _)
    (fun t ht => (weight_bounds h t ⟨hx.trans ht.1,ht.2⟩).2)
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub intervalIntegrable_const hid,
    integral_id, intervalIntegral.integral_const, smul_eq_mul] at hmono
  unfold tailIntegral
  linarith only [hmono]

theorem edge_half {j : ℕ} (hj : j ≤ 1024) : edge j ≤ 1/2 := by
  have : (j:ℝ) ≤ 1024 := by exact_mod_cast hj
  unfold edge
  linarith

theorem price_add (i j : ℕ) : price (i+j) = price i + price j := by
  unfold price; push_cast; ring

theorem price_nonneg (i : ℕ) : 0 ≤ price i := by unfold price; positivity

theorem per_bin {a : ℝ → ℝ} (h : Admissible a) {j : ℕ} (hj : j < 1024) :
    tailIntegral a (edge j) - tailIntegral a (edge (j+1)) +
      (tailIntegral a (1-edge (j+1)) - tailIntegral a (1-edge j)) ≤ price (pairCost j) ∧
    tailIntegral a (1-edge (j+1)) - tailIntegral a (1-edge j) ≤ price (rightCost j) := by
  have h₀ := edge_pos j
  have h₁ := edge_half (j := j+1) hj
  have hab : edge j ≤ edge (j+1) := by rw [next_edge]; linarith
  have hba : 1-edge (j+1) ≤ 1-edge j := by linarith
  have hi := weight_integrable h h₀ hab (by linarith)
  have hr := weight_integrable h (by linarith) hba (by linarith)
  have hi' : IntervalIntegrable (fun x => weight a (1-x)) volume (edge j) (edge (j+1)) := by
    simpa only [sub_sub_cancel] using hr.symm.comp_sub_left 1
  have hdiff : tailIntegral a (edge j) - tailIntegral a (edge (j+1)) =
      ∫ x in edge j..edge (j+1), weight a x := by
    unfold tailIntegral
    rw [← intervalIntegral.integral_add_adjacent_intervals hi
      (weight_integrable h (edge_pos _) (by linarith) le_rfl), add_sub_cancel_right]
  have hdiff' : tailIntegral a (1-edge (j+1)) - tailIntegral a (1-edge j) =
      ∫ x in edge j..edge (j+1), weight a (1-x) := by
    unfold tailIntegral
    rw [intervalIntegral.integral_comp_sub_left, ← intervalIntegral.integral_add_adjacent_intervals hr
      (weight_integrable h (by linarith) (by linarith) le_rfl), add_sub_cancel_right]
  have hae : ∀ᵐ x ∂volume.restrict (Icc (edge j) (edge (j+1))),
      weight a x + weight a (1-x) ≤ (pairCost j:ℝ)/unit ∧
      weight a (1-x) ≤ (rightCost j:ℝ)/unit := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
    filter_upwards [hne, (ae_restrict_iff' measurableSet_Ioo).mp h.reciprocal] with x hne' hx
    intro hxx
    have hp : 0 < x := lt_of_le_of_ne (h₀.trans hxx.1) (Ne.symm hne')
    have hv := hxx.2.trans h₁
    have hprod := hx ⟨hp, by linarith⟩
    exact ⟨pair_bound hj h hxx.1 hxx.2 hp hv hprod, right_bound hj h hxx.1 hxx.2 hp hv hprod⟩
  have hc (i : ℕ) : (∫ _x in edge j..edge (j+1), (i:ℝ)/unit) = price i := by
    rw [intervalIntegral.integral_const, smul_eq_mul, next_edge]
    unfold price; ring
  rw [hdiff, hdiff', ← intervalIntegral.integral_add hi hi', ← hc, ← hc]
  exact ⟨intervalIntegral.integral_mono_ae_restrict hab (hi.add hi') intervalIntegrable_const
    (hae.mono fun _ H => H.1),
    intervalIntegral.integral_mono_ae_restrict hab hi' intervalIntegrable_const
    (hae.mono fun _ H => H.2)⟩

theorem suffix_pair {a : ℝ → ℝ} (h : Admissible a) (j : ℕ) (hj : j ≤ 1024) :
    tailIntegral a (edge j) - tailIntegral a (1-edge j) ≤ price (state j).rest := by
  induction hj using Nat.decreasingInduction with
  | self =>
    have hhalf : 1-edge 1024 = edge 1024 := by norm_num [edge]
    rw [hhalf,sub_self]
    exact price_nonneg _
  | of_succ j hlt ih =>
    rw [← (valid j hlt).debit, price_add]
    linarith only [ih, (per_bin h hlt).1]

theorem prefix_right {a : ℝ → ℝ} (h : Admissible a) (j : ℕ) (hj : j ≤ 1024) :
    tailIntegral a (1-edge j) ≤ price (state j).tail := by
  induction j with
  | zero =>
    have : 1-edge 0 = 1 := by norm_num [edge]
    rw [this, tailIntegral, intervalIntegral.integral_same]
    exact price_nonneg _
  | succ j ih =>
    rw [(valid j hj).credit, price_add]
    linarith only [ih (by omega), (per_bin h (show j < 1024 from hj)).2]

theorem front_continuous {a : ℝ → ℝ} (h : Admissible a) {s : ℝ}
    (hs : 0 ≤ s) (ht : s ≤ 1/2) :
    tailIntegral a s ≤ (D s - 8/10000)*(1-s)^2 := by
  obtain ⟨j,hj,ha,hb⟩ := cover hs ht
  have hi := edge_half (j := j+1) hj
  have hf := front_price hj
  have hd := dlower (by omega) s ha hb
  have hd' : 0 ≤ dval j := by unfold dval; positivity
  have hu := suffix_pair h j hj.le
  have hv := prefix_right h (j+1) hj
  have hw := tail_anti h (show 0 ≤ 1-edge (j+1) by linarith)
    (sub_le_sub_left (show edge j ≤ edge (j+1) by linarith) 1) (by linarith [edge_pos j])
  apply (tail_anti h (edge_pos _) ha (by linarith)).trans
  refine le_trans (b := dval j*(1-edge (j+1))^2) (by linarith only [hu,hv,hw,hf]) ?_
  exact mul_le_mul hd (by gcongr; linarith) (sq_nonneg _) (hd'.trans hd)

theorem back_continuous {a : ℝ → ℝ} (h : Admissible a) {s : ℝ}
    (hs : 1/2 ≤ s) (ht : s ≤ 1) :
    tailIntegral a s ≤ (D s - 8/10000)*(1-s)^2 := by
  obtain ⟨j,hj,ha,hb⟩ := cover (show 0 ≤ 1-s by linarith) (by linarith)
  obtain ⟨hl,hr⟩ := reflect hj
  have hd := dlower (j := m-j-1) (by unfold m; omega) s (by linarith) (by linarith)
  rcases back_price hj with h₀|h₀
  · exact (tail_simple h (by linarith) ht).trans (mul_le_mul_of_nonneg_right
      (h₀.le.trans hd) (sq_nonneg _))
  · have hi := edge_half (j := j+1) hj
    have hv := prefix_right h (j+1) hj
    have hd' : 0 ≤ dval (m-j-1) := by unfold dval; positivity
    apply (tail_anti h (show 0 ≤ 1-edge (j+1) by linarith) (by linarith) ht).trans
    exact (hv.trans h₀.le).trans (mul_le_mul hd
      ((sq_le_sq₀ (edge_pos _) (by linarith)).mpr ha) (sq_nonneg _) (hd'.trans hd))

/-- The integer grid certificate implies the continuous integral bound, including
both endpoints and arbitrary jumps of the monotone weight. -/
theorem integral_bound {a : ℝ → ℝ} (h : Admissible a) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    (∫ y in s..1, (1-y)*q a y) ≤ (D s - 8/10000)*(1-s)^2 := by
  rcases le_total s (1/2) with ht|ht
  · exact front_continuous h hs.1 ht
  · exact back_continuous h ht hs.2
end PoissonMaster.Schur
