module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveRothLehmerAndPisot

noncomputable section
open Filter Topology


variable {K : Type*} [NormedField K]

/-- The final index attaining the maximum coefficient norm. -/
structure StrassmannIndex (a : ℕ → K) (d : ℕ) : Prop where
  positive : 0 < ‖a d‖
  dominates : ∀ j, ‖a j‖ ≤ ‖a d‖
  right : ∀ j > d, ‖a j‖ < ‖a d‖

lemma strassmann_prefix {a : ℕ → K} {N k : ℕ} (hk : k ≤ N) (hn : a k ≠ 0)
    (ht : ∀ i > N, ‖a i‖ < ‖a k‖) : ∃ d ≤ N, StrassmannIndex a d := by
  classical
  let s := Finset.range (N+1)
  have hmem (i : ℕ) : i ∈ s ↔ i ≤ N := by simp [s]
  obtain ⟨m, hm, hmax⟩ := s.exists_max_image (fun i ↦ ‖a i‖) ⟨k, (hmem k).mpr hk⟩
  let u := s.filter (fun i ↦ ‖a i‖ = ‖a m‖)
  have hu : u.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hm, rfl⟩⟩
  let d := u.max' hu
  obtain ⟨hd, he⟩ := Finset.mem_filter.mp (u.max'_mem hu)
  have hkd := hmax k ((hmem k).mpr hk)
  have hle : ∀ i, ‖a i‖ ≤ ‖a m‖ := by
    intro i
    rcases le_or_gt i N with hi | hi
    · exact hmax i ((hmem i).mpr hi)
    · exact (ht i hi).le.trans hkd
  refine ⟨d, (hmem d).mp hd, ?_, ?_, ?_⟩
  · rw [he]
    exact (norm_pos_iff.mpr hn).trans_le hkd
  · rw [he]
    exact hle
  · intro i hi
    rw [he]
    rcases le_or_gt i N with hN | hN
    · refine lt_of_le_of_ne (hle i) (fun heq ↦ hi.not_ge ?_)
      exact u.le_max' i (Finset.mem_filter.mpr ⟨(hmem i).mpr hN, heq⟩)
    · exact (ht i hN).trans_le hkd

lemma strassmann_index {a : ℕ → K} (ha : Tendsto a atTop (𝓝 0)) (hn : a ≠ 0) :
    ∃ d, StrassmannIndex a d := by
  obtain ⟨k, hk⟩ : ∃ k, a k ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (NormedAddGroup.tendsto_nhds_zero.mp ha _
    (norm_pos_iff.mpr hk))
  obtain ⟨d, _, hd⟩ := strassmann_prefix (le_max_left k N) hk
    (fun i hi ↦ hN i ((le_max_right k N).trans hi.le))
  exact ⟨d, hd⟩

def restrictedValue (a : ℕ → K) (x : K) : K := ∑' j, a j * x^j

/-- Coefficients of the divided difference at a point of the closed unit disk. -/
def dividedTail (a : ℕ → K) (r : K) (n : ℕ) : K :=
  restrictedValue (fun j ↦ a (n+1+j)) r

lemma unitPowerNorm (x : K) (hx : ‖x‖ ≤ 1) (y : K) (n : ℕ) : ‖y * x^n‖ ≤ ‖y‖ := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)

lemma shifted_tends {a : ℕ → K} (ha : Tendsto a atTop (𝓝 0)) (n : ℕ) :
    Tendsto (fun j ↦ a (n+j)) atTop (𝓝 0) := by
  simpa [Function.comp_def, Nat.add_comm] using ha.comp (tendsto_add_atTop_nat n)

variable [IsUltrametricDist K]

lemma dividedTail_le {a : ℕ → K} {r : K} (hr : ‖r‖ ≤ 1) {n : ℕ} {C : ℝ}
    (h : ∀ i > n, ‖a i‖ ≤ C) : ‖dividedTail a r n‖ ≤ C :=
  IsUltrametricDist.norm_tsum_le_of_forall_le (fun j ↦
    (unitPowerNorm r hr (a (n+1+j)) j).trans (h (n+1+j) (by omega)))

lemma dividedTail_lt {a : ℕ → K} (ha : Tendsto a atTop (𝓝 0)) {r : K}
    (hr : ‖r‖ ≤ 1) {n : ℕ} {C : ℝ} (h : ∀ i > n, ‖a i‖ < C) : ‖dividedTail a r n‖ < C := by
  by_cases h0 : (fun j ↦ a (n+1+j)) = 0
  · have hv : dividedTail a r n = 0 := by rw [dividedTail, h0]; simp [restrictedValue]
    rw [hv, norm_zero]
    exact (norm_nonneg _).trans_lt (h (n+1) (by omega))
  obtain ⟨m, hm⟩ := strassmann_index (shifted_tends ha (n+1)) h0
  refine lt_of_le_of_lt ?_ (h (n+1+m) (by omega))
  exact IsUltrametricDist.norm_tsum_le_of_forall_le (fun j ↦
    (unitPowerNorm r hr (a (n+1+j)) j).trans (hm.dominates j))

lemma dividedTail_tends {a : ℕ → K} (ha : Tendsto a atTop (𝓝 0)) {r : K}
    (hr : ‖r‖ ≤ 1) : Tendsto (dividedTail a r) atTop (𝓝 0) := by
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (NormedAddGroup.tendsto_nhds_zero.mp ha _ hε)
  exact eventually_atTop.mpr ⟨N, fun n hn ↦ dividedTail_lt ha hr
    (fun i hi ↦ hN i (hn.trans hi.le))⟩

variable [CompleteSpace K]

lemma restricted_summable {a : ℕ → K} (ha : Tendsto a atTop (𝓝 0)) {x : K} (hx : ‖x‖ ≤ 1) :
    Summable (fun j ↦ a j * x^j) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
  exact squeeze_zero_norm (fun j ↦ unitPowerNorm x hx (a j) j)
    (tendsto_zero_iff_norm_tendsto_zero.mp ha)

lemma restricted_split {a : ℕ → K} (ha : Tendsto a atTop (𝓝 0)) {x : K} (hx : ‖x‖ ≤ 1) :
    restrictedValue a x = a 0 + restrictedValue (fun j ↦ a (1+j)) x * x := by
  unfold restrictedValue
  rw [(restricted_summable ha hx).tsum_eq_zero_add,
      ← (restricted_summable (shifted_tends ha 1) hx).tsum_mul_right]
  simp [pow_succ, mul_assoc, Nat.add_comm]

lemma dividedTail_step {a : ℕ → K} (ha : Tendsto a atTop (𝓝 0)) {r : K}
    (hr : ‖r‖ ≤ 1) (n : ℕ) :
    dividedTail a r n = a (n+1) + dividedTail a r (n+1) * r := by
  simpa [dividedTail, ← Nat.add_assoc] using restricted_split (shifted_tends ha (n+1)) hr

lemma strassmann_division {a : ℕ → K} (ha : Tendsto a atTop (𝓝 0))
    {r : K} (hr : ‖r‖ ≤ 1) (hzero : restrictedValue a r = 0) {x : K} (hx : ‖x‖ ≤ 1) :
    restrictedValue a x = (x-r) * restrictedValue (dividedTail a r) x := by
  let b := dividedTail a r
  have hb : Tendsto b atTop (𝓝 0) := dividedTail_tends ha hr
  have h0 : a 0 + b 0 * r = 0 := (restricted_split ha hr).symm.trans hzero
  have h1 : restrictedValue (fun j ↦ a (1+j)) x =
      restrictedValue b x - restrictedValue (fun j ↦ b (1+j)) x * r := by
    unfold restrictedValue
    have hs := restricted_summable (shifted_tends hb 1) hx
    rw [← hs.tsum_mul_right, ← (restricted_summable hb hx).tsum_sub (hs.mul_right r)]
    apply tsum_congr
    intro j
    have hj : b j = a (1+j) + b (1+j) * r := by
      rw [Nat.add_comm 1 j]; exact dividedTail_step ha hr j
    rw [hj]
    ring
  rw [restricted_split ha hx, h1]
  change _ = (x-r) * restrictedValue b x
  have e : restrictedValue b x = b 0 + restrictedValue (fun j ↦ b (1+j)) x * x :=
    restricted_split hb hx
  linear_combination h0 + r*e

#print axioms strassmann_prefix
#print axioms strassmann_index
#print axioms unitPowerNorm
#print axioms shifted_tends
#print axioms dividedTail_le
#print axioms dividedTail_lt
#print axioms dividedTail_tends
#print axioms restricted_summable
#print axioms restricted_split
#print axioms dividedTail_step
#print axioms strassmann_division

end
end EffectiveRothLehmerAndPisot
