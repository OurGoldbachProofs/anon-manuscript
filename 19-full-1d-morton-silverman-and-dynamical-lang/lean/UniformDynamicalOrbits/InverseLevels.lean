import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace UniformDynamicalOrbits.InverseLevels

/-- On distinct first-arrival levels the critical values occur only once. -/
def CriticalBudget (loss : ℕ → ℕ) (B : ℕ) : Prop :=
  ∀ k, ∑ i ∈ Finset.range k, loss i ≤ B

/-- A critical child costs at most twice its ramification defect. -/
theorem simpleChildCost {e : ℕ} (hh : 2 ≤ e) : e ≤ 2 * (e - 1) := by omega

theorem largeLevel (size loss : ℕ → ℕ) {B d R : ℕ}
    (hd : 2 ≤ d) (budget : CriticalBudget loss B)
    (live : ∀ i, 1 ≤ size i)
    (step : ∀ i, d * size i ≤ size (i+1) + loss i) :
    ∃ i ≤ B + R, R ≤ size i := by
  let k := B + R
  have h : ∀ i, 1 ≤ size (i+1) + loss i - size i := by
    intro i
    have hg := Nat.mul_le_mul_right (size i) hd
    have hs := step i
    have hl := live i
    omega
  have t : ∀ n, n + size 0 ≤ size n + ∑ i ∈ Finset.range n, loss i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hn := h n
      omega
  refine ⟨k, le_rfl, ?_⟩
  have ht := t k
  have hb := budget k
  unfold k at *
  omega

theorem persistence {u v d : ℕ} (hd : 2 ≤ d) (hu : 5 ≤ u)
    (h : d*u ≤ v + 4*(d-1)) : u < v := by
  have h₁ := Nat.mul_le_mul (show 1 ≤ d-1 by omega) (show 1 ≤ u-4 by omega)
  have h₂ : (d-1)*(u-4) + 4*(d-1) + u = d*u := by
    rw [mul_comm 4, ← Nat.left_distrib, Nat.sub_add_cancel (by omega : 4 ≤ u),
      ← Nat.succ_mul, show (d-1).succ = d by omega]
  omega

theorem ramificationBlock {d a b c : ℕ} (ha : a ≤ d) (hb : b ≤ d) (hc : c ≤ d)
    (gap : a < d ∨ b < d ∨ c < d) : a*b*c ≤ d^2*(d-1) := by
  rcases gap with h | h | h
  · calc
      _ ≤ (d-1)*d*d := Nat.mul_le_mul (Nat.mul_le_mul (by omega) hb) hc
      _ = _ := by ring
  · calc
      _ ≤ d*(d-1)*d := Nat.mul_le_mul (Nat.mul_le_mul ha (by omega)) hc
      _ = _ := by ring
  · rw [pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul ha hb) (by omega)

/-- A factor of three in the truncated estimate is charged only at the maximum weight. -/
theorem weightedDeficit {ι : Type*} (T : Finset ι) (mult mass : ι → ℝ)
    {height err cap : ℝ} (hp : 0 ≤ cap) (hm : ∀ i ∈ T, mult i ≤ cap)
    (upper : ∀ i ∈ T, mass i ≤ height)
    (lower : ((T.card : ℝ) - 3) * height - err ≤ ∑ i ∈ T, mass i) :
    (∑ i ∈ T, mult i) * height - cap * (3 * height + err) ≤
      ∑ i ∈ T, mult i * mass i := by
  have h := Finset.sum_le_sum (s := T) (f := fun i => mult i * (height - mass i))
    (g := fun i => cap * (height - mass i))
    (fun i hi => mul_le_mul_of_nonneg_right (hm i hi) (sub_nonneg.mpr (upper i hi)))
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h
  simp_rw [mul_sub (mult _) height] at h
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h
  linarith [mul_le_mul_of_nonneg_left lower hp]

end UniformDynamicalOrbits.InverseLevels

#print axioms UniformDynamicalOrbits.InverseLevels.simpleChildCost
#print axioms UniformDynamicalOrbits.InverseLevels.largeLevel
#print axioms UniformDynamicalOrbits.InverseLevels.persistence
#print axioms UniformDynamicalOrbits.InverseLevels.ramificationBlock
#print axioms UniformDynamicalOrbits.InverseLevels.weightedDeficit
