module

public import EffectiveRothLehmerAndPisot.StrassmannCount

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveRothLehmerAndPisot

noncomputable section
open Filter Topology


variable {K : Type*} [NormedField K]

def dividedDifference (f : ℕ → K) (k : ℕ) : K := (fwdDiff 1)^[k] f 0 / k.factorial

/-- Convert Newton coefficients to ordinary powers on the entire closed disk. -/
def newtonPower (a : ℕ → K) (j : ℕ) : K := ∑' k, a k * (descPochhammer K k).coeff j

lemma newton_zero_above {k j : ℕ} (h : k < j) : (descPochhammer K k).coeff j = 0 := by
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  rwa [descPochhammer_natDegree]

variable [IsUltrametricDist K] {a : ℕ → K}

lemma newton_term_le (k j : ℕ) :
    ‖a k * (descPochhammer K k).coeff j‖ ≤ ‖a k‖ := by
  rw [norm_mul, ← descPochhammer_map (Int.castRingHom K), Polynomial.coeff_map]
  exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)

lemma newtonPower_bound {j : ℕ} {C : ℝ} (hc : 0 ≤ C) (h : ∀ k ≥ j, ‖a k‖ ≤ C) :
    ‖newtonPower a j‖ ≤ C := by
  apply IsUltrametricDist.norm_tsum_le_of_forall_le
  intro k
  rcases le_or_gt j k with hk | hk
  · exact (newton_term_le k j).trans (h k hk)
  · simp only [newton_zero_above hk, mul_zero, norm_zero, hc]

lemma newtonPower_tends (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (newtonPower a) atTop (𝓝 0) := by
  rw [NormedAddGroup.tendsto_nhds_zero] at *
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ha (ε/2) (by linarith))
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  exact newtonPower_bound (by linarith) fun k hk ↦ (hN k (hn.trans hk)).le

variable [CompleteSpace K]

lemma newton_summable (ha : Tendsto a atTop (𝓝 0)) {x : K} (hx : ‖x‖ ≤ 1) :
    Summable (Function.uncurry fun k j ↦ a k * (descPochhammer K k).coeff j * x^j) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (NormedAddGroup.tendsto_nhds_zero.mp ha ε hε)
  rw [eventually_cofinite]
  refine (Set.finite_Iic (N,N)).subset ?_
  rintro ⟨k,j⟩ h
  change ¬ ‖a k * (descPochhammer K k).coeff j * x^j‖ < ε at h
  have h1 : k < N := by
    by_contra! hk
    exact h ((unitPowerNorm x hx _ j).trans_lt ((newton_term_le k j).trans_lt (hN k hk)))
  have h2 : j ≤ k := by
    by_contra! hj
    rw [newton_zero_above hj, mul_zero, zero_mul, norm_zero] at h
    exact h hε
  exact ⟨h1.le, h2.trans h1.le⟩

lemma newton_eval (ha : Tendsto a atTop (𝓝 0)) {x : K} (hx : ‖x‖ ≤ 1) :
    restrictedValue (newtonPower a) x = ∑' k, a k * (descPochhammer K k).eval x := by
  unfold restrictedValue newtonPower
  simp_rw [← tsum_mul_right]
  rw [(newton_summable ha hx).tsum_comm]
  apply tsum_congr
  intro k
  rw [Polynomial.eval_eq_sum_range, descPochhammer_natDegree, Finset.mul_sum,
    tsum_eq_sum (s := Finset.range (k+1))]
  · simp only [mul_assoc]
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [newton_zero_above (by omega : k < j), mul_zero, zero_mul]

theorem newton_interpolation [CharZero K] {f : ℕ → K}
    (ha : Tendsto (dividedDifference f) atTop (𝓝 0)) (n : ℕ) :
    restrictedValue (newtonPower (dividedDifference f)) (n : K) = f n := by
  rw [newton_eval ha (IsUltrametricDist.norm_natCast_le_one _ _)]
  simp_rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul]
  rw [tsum_eq_sum (s := Finset.range (n+1))]
  · have h := shift_eq_sum_fwdDiff_iter 1 f n 0
    simp only [smul_eq_mul, mul_one, zero_add, nsmul_eq_mul] at h
    refine Eq.trans ?_ h.symm
    apply Finset.sum_congr rfl
    intro k _
    rw [dividedDifference]
    have hk : (k.factorial : K) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    field_simp
  · intro j hj
    rw [Finset.mem_range] at hj
    simp [Nat.choose_eq_zero_of_lt (by omega : n < j)]

/-- A single sample whose norm exceeds the certified tail gives a computable
root-count bound, with no comparison between infinite sums. -/
theorem newton_root_bound [CharZero K] {f : ℕ → K}
    (ha : Tendsto (dividedDifference f) atTop (𝓝 0))
    {N m : ℕ} {C : ℝ} (hC : 0 ≤ C) (hs : C < ‖f m‖)
    (ht : ∀ k > N, ‖dividedDifference f k‖ ≤ C) :
    ∃ d ≤ N, StrassmannIndex (newtonPower (dividedDifference f)) d := by
  let b := newtonPower (dividedDifference f)
  have he : restrictedValue b (m : K) = f m := newton_interpolation ha m
  have hn : b ≠ 0 := by
    intro hb
    rw [hb] at he
    simp [restrictedValue] at he
    rw [← he, norm_zero] at hs
    exact hs.not_ge hC
  obtain ⟨d, hd⟩ := strassmann_index (newtonPower_tends ha) hn
  refine ⟨d, ?_, hd⟩
  by_contra! h
  have hbound : ‖b d‖ ≤ C := newtonPower_bound hC (fun k hk ↦ ht _ (h.trans_le hk))
  apply hs.not_ge
  rw [← he]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le (fun j ↦
    (unitPowerNorm _ (IsUltrametricDist.norm_natCast_le_one _ m) (b j) j).trans
      ((hd.dominates j).trans hbound))

#print axioms newton_zero_above
#print axioms newton_term_le
#print axioms newtonPower_bound
#print axioms newtonPower_tends
#print axioms newton_summable
#print axioms newton_eval
#print axioms newton_interpolation
#print axioms newton_root_bound

end
end EffectiveRothLehmerAndPisot
