import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace HigherDimSmallPoints
open TopologicalSpace Filter Topology

section Orbit

variable {X : Type*} {f : X → X}

/-- Time after which testing membership in a closed locus adds no condition.
Apply on the whole parameter space, not separately on the fibres. -/
theorem universalWindow [TopologicalSpace X] [NoetherianSpace X]
    (hf : Continuous f) {Z : Set X} (hZ : IsClosed Z) :
    ∃ B : ℕ, ∀ x : X, (∀ j ≤ B, f^[j] x ∈ Z) → ∀ j : ℕ, f^[j] x ∈ Z := by
  let U : ℕ → Set X := fun j => f^[j] ⁻¹' Zᶜ
  obtain ⟨t, ht⟩ := (NoetherianSpace.isCompact (⋃ j, U j)).elim_finite_subcover U
    (fun i => hZ.isOpen_compl.preimage (hf.iterate i)) Set.Subset.rfl
  obtain ⟨B, hB⟩ := t.finite_toSet.bddAbove
  refine ⟨B, fun x hx j => ?_⟩
  by_contra h
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ht (Set.mem_iUnion.mpr ⟨j, h⟩))
  obtain ⟨hm, ho⟩ := Set.mem_iUnion.mp hi
  exact ho (hx i (hB hm))

theorem heightIterate {h : X → ℝ} {q : ℝ}
    (scale : ∀ x, h (f x) = q * h x) (x : X) (n : ℕ) :
    h (f^[n] x) = q ^ n * h x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', scale, ih, pow_succ', mul_assoc]

/-- A uniform small-height inclusion on the universal space forces an
invariant locus and an explicit height gap for all escaping points. -/
theorem invariantGap [TopologicalSpace X] [NoetherianSpace X]
    (hf : Continuous f) {Z : Set X} (hZ : IsClosed Z) :
    ∃ B : ℕ, ∀ (h : X → ℝ) (q : ℝ), 1 < q → (∀ x, h (f x) = q * h x) →
      ∀ (x : X) (L : ℝ), 0 ≤ L →
      (∀ j : ℕ, h (f^[j] x) ≤ L → f^[j] x ∈ Z) →
      h x ≤ L / q ^ B → ∀ j : ℕ, f^[j] x ∈ Z := by
  obtain ⟨B, hB⟩ := universalWindow hf hZ
  refine ⟨B, fun h q hq scale x L hL hsmall hx => hB x fun j hj => hsmall j ?_⟩
  have hq0 : 0 < q := by linarith
  rw [heightIterate scale]
  calc
    q ^ j * h x ≤ q ^ j * (L / q ^ B) :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    _ ≤ q ^ B * (L / q ^ B) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq.le hj) (by positivity)
    _ = L := mul_div_cancel₀ L (by positivity)

theorem denseEscape [TopologicalSpace X] (x : X)
    (hd : Dense (Set.range fun i : ℕ => f^[i] x)) {Z : Set X}
    (hz : IsClosed Z) (hp : Z ≠ Set.univ) : ∃ i : ℕ, f^[i] x ∉ Z := by
  by_contra! h
  have hs : (Set.range fun i : ℕ => f^[i] x) ⊆ Z := Set.range_subset_iff.mpr h
  have hc := hz.closure_subset_iff.mpr hs
  rw [hd.closure_eq] at hc
  exact hp (Set.univ_subset_iff.mp hc)

/-- One common repetition yields a finite bound from an equation-locus bound.
The same index works on every extension in the degree range. -/
theorem commonRepeat (M : ℕ) (x : X) (h : ∃ i j : ℕ, i < j ∧ j ≤ M ∧ f^[i] x = f^[j] x) :
    f^[M] x = f^[M + M.factorial] x := by
  obtain ⟨i, j, hij, hj, eq⟩ := h
  have hp : 0 < j - i := by omega
  have hp' : f^[j - i] (f^[M] x) = f^[M] x := by
    calc
      _ = f^[M-i] (f^[j] x) := by
        rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
        rw [show j - i + M = M - i + j by omega]
      _ = f^[M-i] (f^[i] x) := by rw [eq]
      _ = f^[M] x := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hp (by omega : j - i ≤ M)
  rw [Nat.add_comm, Function.iterate_add_apply, hk, Function.iterate_mul]
  exact (Function.iterate_fixed hp' k).symm

end Orbit

/-- Comparison of canonical limits for a factor of a polarized map.
The additive constant, including any coefficient height, disappears. -/
theorem factorHeight {q A C a b : ℝ} (hq : 1 < q) (u v : ℕ → ℝ)
    (hu : Tendsto (fun n => u n / q ^ n) atTop (𝓝 a))
    (hv : Tendsto (fun n => v n / q ^ n) atTop (𝓝 b))
    (bound : ∀ n, v n ≤ A * u n + C) : b ≤ A * a := by
  have hc := (tendsto_pow_atTop_atTop_of_one_lt hq).const_div_atTop C
  have ht := (hu.const_mul A).add hc
  rw [add_zero] at ht
  apply le_of_tendsto_of_tendsto hv ht
  filter_upwards with n
  have hq0 : 0 < q := by linarith
  simpa only [add_div, mul_div_assoc] using
    div_le_div_of_nonneg_right (bound n) (show 0 ≤ q ^ n by positivity)

/-- Local pole inequalities plus the degree formula force a regular derivation.
The support need not be forward invariant. -/
theorem noPoles {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ι)
    (e r w : ι → ℝ) (q : ℝ) (hq : 1 < q)
    (he : ∀ a ∈ S, 0 ≤ e a) (hw : ∀ a ∈ S, 0 < w a)
    (localBound : ∀ a ∈ S, r a * e (f a) ≤ e a)
    (degree : ∀ b ∈ S, 0 < e b →
      ∑ a ∈ S with f a = b, w a * r a = q * w b) :
    ∀ a ∈ S, e a = 0 := by
  let R := S.filter (fun a => f a ∈ S)
  have hR : R ⊆ S := Finset.filter_subset _ _
  have hmap : ∀ a ∈ R, f a ∈ S := fun _ ha => (Finset.mem_filter.mp ha).2
  have estimate : q * (∑ b ∈ S, w b * e b) ≤ ∑ a ∈ S, w a * e a := by
    calc
      _ = ∑ b ∈ S, ∑ a ∈ R with f a = b, w a * r a * e (f a) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b hb
        have hr : R.filter (fun a => f a = b) = S.filter (fun a => f a = b) := by
          ext a
          simp only [R, Finset.mem_filter]
          grind
        rw [hr]
        have hf : (∑ a ∈ S with f a = b, w a * r a * e (f a)) =
            (∑ a ∈ S with f a = b, w a * r a) * e b := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
        rw [hf]
        rcases (he b hb).eq_or_lt with hz | hp
        · rw [← hz, mul_zero, mul_zero, mul_zero]
        · rw [degree b hb hp, mul_assoc]
      _ = ∑ a ∈ R, w a * r a * e (f a) := Finset.sum_fiberwise_of_maps_to hmap _
      _ ≤ ∑ a ∈ R, w a * e a := by
        apply Finset.sum_le_sum
        intro a ha
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (localBound a (hR ha)) (hw a (hR ha)).le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hR fun a ha _ =>
        mul_nonneg (hw a ha).le (he a ha)
  have hn : ∀ a ∈ S, 0 ≤ w a * e a :=
    fun a ha => mul_nonneg (hw a ha).le (he a ha)
  have hz : (∑ a ∈ S, w a * e a) = 0 := by
    by_contra h
    have hp := lt_of_le_of_ne (Finset.sum_nonneg hn) (Ne.symm h)
    exact (not_lt_of_ge estimate) (lt_mul_of_one_lt_left hp hq)
  intro a ha
  exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hn).mp hz a ha)).resolve_left
    (hw a ha).ne'

#print axioms universalWindow
#print axioms heightIterate
#print axioms invariantGap
#print axioms denseEscape
#print axioms commonRepeat
#print axioms factorHeight
#print axioms noPoles
end HigherDimSmallPoints
