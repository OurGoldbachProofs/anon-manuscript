import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace HigherDimDynamics.Height
open Filter Topology
variable {X : Type*} {q C H : ℝ}

/-- Local logarithmic rows after evaluating the adjugate identity.
    The minor column disappears by the product formula. -/
theorem stepOfMinor {ι : Type*} [Fintype ι] (w u v a δ e l : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (s : ℝ)
    (pf : ∑ i, w i * δ i = 0)
    (lower : ∀ i, δ i + q * u i ≤ (s - 1) * a i + l i + v i)
    (upper : ∀ i, v i ≤ a i + e i + q * u i)
    (c₁ : (s - 1) * (∑ i, w i * a i) + ∑ i, w i * l i ≤ C)
    (c₂ : (∑ i, w i * a i) + ∑ i, w i * e i ≤ C) :
    |(∑ i, w i * v i) - q * ∑ i, w i * u i| ≤ C := by
  have hl := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (lower i) (hw i)
  have hu := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (upper i) (hw i)
  simp only [mul_add, mul_left_comm (w _) q, mul_left_comm (w _) (s-1),
    Finset.sum_add_distrib, ← Finset.mul_sum, pf] at hl hu
  rw [abs_le]
  constructor <;> linarith only [hl, hu, c₁, c₂]

noncomputable def normalized (f : X → X) (h : X → ℝ) (q : ℝ) (x : X) (n : ℕ) :=
  h (f^[n] x) / q^n

theorem telescope (f : X → X) (h : X → ℝ) (x : X) (hq : 1 < q)
    (step : ∀ z, |h (f z) - q * h z| ≤ C) :
    ∃ H : ℝ, Tendsto (normalized f h q x) atTop (𝓝 H) ∧ |h x - H| ≤ C / (q - 1) := by
  have hq₀ : 0 < q := by linarith
  have hr : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hd (n : ℕ) :
      dist (normalized f h q x n) (normalized f h q x (n+1)) ≤ (C/q) * (q⁻¹)^n := by
    rw [dist_comm, Real.dist_eq, normalized, normalized, Function.iterate_succ_apply',
      pow_succ, inv_pow, ← div_eq_mul_inv, div_div, mul_comm q (q^n)]
    rw [show h (f (f^[n] x)) / (q^n*q) - h (f^[n] x) / q^n =
        (h (f (f^[n] x)) - q*h (f^[n] x)) / (q^n*q) by field_simp,
      abs_div, abs_of_pos (by positivity : 0 < q^n*q)]
    exact div_le_div_of_nonneg_right (step (f^[n] x)) (by positivity)
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hr hd)
  refine ⟨a, ha, ?_⟩
  have h₀ := dist_le_of_le_geometric_of_tendsto _ _ hr hd ha 0
  simp only [Real.dist_eq, normalized, pow_zero, Function.iterate_zero_apply,
    div_one, mul_one] at h₀
  convert h₀ using 1
  have : 1 - q⁻¹ ≠ 0 := by linarith
  have : q - 1 ≠ 0 := by linarith
  field_simp

theorem macaulay (f : X → X) (h : X → ℝ) (x : X) (hq : 1 < q) (A : ℝ)
    (step : ∀ z, |h (f z) - q * h z| ≤ C) (budget : C ≤ A * H * (q - 1)) :
    ∃ c : ℝ, Tendsto (normalized f h q x) atTop (𝓝 c) ∧ |h x - c| ≤ A * H := by
  obtain ⟨c, hc, b⟩ := telescope f h x hq step
  exact ⟨c, hc, b.trans ((div_le_iff₀ (by linarith : 0 < q-1)).mpr budget)⟩

/-- Compare a generic linear section upstairs with its partition by the
    image points. The two geometric cardinal identifications are explicit. -/
theorem sectionDegree {T U V : Type*} [Fintype T] [Fintype U] [Fintype V]
    {d a b : ℕ} (top : T ≃ Fin (d^a) × U) (fib : T ≃ Fin b × V) :
    b * Fintype.card V = d^a * Fintype.card U := by
  simpa only [Fintype.card_prod, Fintype.card_fin] using Fintype.card_congr (fib.symm.trans top)

theorem degreeProduct {d a : ℕ} (deg index : ℕ → ℕ)
    (step : ∀ i, index i * deg (i+1) = d^a * deg i) (r : ℕ) :
    (∏ i ∈ Finset.range r, index i) * deg r = (d^a)^r * deg 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, mul_assoc, step, mul_left_comm, ih, pow_succ', mul_assoc]

theorem cycleIndex {d a : ℕ} (deg index : ℕ → ℕ)
    (step : ∀ i, index i * deg (i+1) = d^a * deg i)
    {r : ℕ} (cycle : deg r = deg 0) (h₀ : 0 < deg 0) :
    ∏ i ∈ Finset.range r, index i = d^(a*r) := by
  apply mul_right_cancel₀ h₀.ne'
  rw [pow_mul, ← degreeProduct deg index step r, cycle]

theorem maxDegreeStep {d a e b t : ℕ} (step : b * t = d^a * e) (hd : 0 < d) (he : 0 < e) :
    t < e ↔ d^a < b := by
  have hb : 0 < b := by
    by_contra! h
    have hz : b = 0 := by omega
    subst b
    have hp : 0 < d^a * e := by positivity
    rw [← step, zero_mul] at hp
    omega
  rw [← Nat.mul_lt_mul_left hb, step, Nat.mul_lt_mul_right he]

theorem commonRepeat {f : X → X} {x : X} {i j M : ℕ} (hij : i < j) (hj : j ≤ M)
    (h : f^[i] x = f^[j] x) (P : ℕ) (hP : j-i ∣ P) :
    f^[M+P] x = f^[M] x := by
  have eq : f^[j-i] (f^[M] x) = f^[M] x := by
    rw [← Function.iterate_add_apply,
      show j-i+M = M-i+j by omega, Function.iterate_add_apply, ← h,
      ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : i ≤ M)]
  obtain ⟨k, rfl⟩ := hP
  rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_mul]
  exact (Function.iterate_fixed eq k)

theorem countOrbit {f : X → X} {S : Set X} {B M : ℕ}
    (small : ∀ x ∈ S, ∃ i j : ℕ, i < j ∧ j ≤ M ∧ f^[i] x = f^[j] x)
    (finite : {x | f^[M+M.factorial] x = f^[M] x}.Finite)
    (cap : {x | f^[M+M.factorial] x = f^[M] x}.ncard ≤ B) :
    S.Finite ∧ S.ncard ≤ B := by
  have sub : S ⊆ {x | f^[M+M.factorial] x = f^[M] x} := by
    intro x hx
    obtain ⟨i,j,hij,hj,h⟩ := small x hx
    exact commonRepeat hij hj h _ (Nat.dvd_factorial (by omega) (by omega))
  exact ⟨finite.subset sub, (Set.ncard_le_ncard sub finite).trans cap⟩

#print axioms stepOfMinor
#print axioms telescope
#print axioms macaulay
#print axioms sectionDegree
#print axioms degreeProduct
#print axioms cycleIndex
#print axioms maxDegreeStep
#print axioms commonRepeat
#print axioms countOrbit
end HigherDimDynamics.Height
