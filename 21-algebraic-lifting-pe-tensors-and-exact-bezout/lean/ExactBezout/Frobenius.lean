import ExactBezout.Exact

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Universal.Frequency
open MvPolynomial
variable {ι K S : Type} [Field K] [Fintype ι] [DecidableEq ι]

def additiveSystem (p : ℕ) (A : Matrix ι ι K) (G : ι → MvPolynomial ι K) (c : ι → K)
    (i : ι) : MvPolynomial ι K :=
  (∑ j, C (A i j) * X j) + G i ^ p - C (c i)

/-- A nonlinear fibre, without a simple-root hypothesis or restriction on the field size. -/
theorem frobeniusFiber (p : ℕ) [CharP K p] (A : Matrix ι ι K) (ha : A.det ≠ 0)
    (G : ι → MvPolynomial ι K) (c : ι → K) (w d : ι → ℕ) (hw : ∀ i, 0 < w i)
    (hd : ∀ i, weightedTotalDegree w (additiveSystem p A G c i) ≤ w i * d i) :
    let T := {x : ι → K // ∀ i, (∑ j, A i j * x j) + eval x (G i) ^ p = c i}
    Finite T ∧ Nat.card T ≤ ∏ i, d i := by
  intro T
  refine finiteOfFamily T _ fun x hx =>
    weightedFamilyBound _ w d hw hd (fun s => (x s).val) (Subtype.val_injective.comp hx) ?_ ?_
  · intro s i
    simp [additiveSystem, (x s).property i]
  intro s
  convert ha using 2
  ext i j
  simp [additiveSystem, pderiv_X, Pi.single_apply, apply_ite]

variable {B : Type} [Fintype B]

omit [Fintype ι] [DecidableEq ι] in
theorem logDerivative (j : ι) (e : ι →₀ ℕ) (c : K) :
    pderiv j (monomial e c) * X j = monomial e (c * e j) := by
  rw [pderiv_monomial]
  by_cases h : e j = 0
  · simp [h]
  have hu : e - Finsupp.single j 1 + Finsupp.single j 1 = e :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h))
  rw [← pow_one (X j : MvPolynomial ι K), ← monomial_add_single, hu]

def pivotSystem (a : ι → ι →₀ ℕ) (b : ι → B → ι →₀ ℕ)
    (c : ι → K) (r : ι → B → K) (i : ι) : MvPolynomial ι K :=
  monomial (a i) (c i) + ∑ t, monomial (b i t) (r i t)

/-- Nonzero coordinates make the logarithmic Jacobian a row rescaling of the pivot matrix. -/
theorem pivotFamily [Fintype S] (a : ι → ι →₀ ℕ) (b : ι → B → ι →₀ ℕ)
    (c : ι → K) (r : ι → B → K) (hc : ∀ i, c i ≠ 0)
    (ha : (Matrix.of fun i j => (a i j : K)).det ≠ 0)
    (hb : ∀ i t j, (b i t j : K) = 0)
    (w d : ι → ℕ) (hw : ∀ i, 0 < w i)
    (h₁ : ∀ i, Finsupp.weight w (a i) ≤ w i * d i)
    (h₂ : ∀ i t, Finsupp.weight w (b i t) ≤ w i * d i)
    (x : S → ι → K) (hx : Function.Injective x) (hn : ∀ s j, x s j ≠ 0)
    (hz : ∀ s i, eval (x s) (pivotSystem a b c r i) = 0) :
    Fintype.card S ≤ ∏ i, d i := by
  refine weightedFamilyBound _ w d hw ?_ x hx hz ?_
  · intro i
    apply Finset.sup_le
    intro e he
    rcases Finset.mem_union.mp (support_add he) with h|h
    · have he' := Finset.mem_singleton.mp (support_monomial_subset h)
      exact he'.symm ▸ h₁ i
    obtain ⟨t,_,ht⟩ := Finset.mem_biUnion.mp (support_sum h)
    have he' := Finset.mem_singleton.mp (support_monomial_subset ht)
    exact he'.symm ▸ h₂ i t
  intro s
  let J := Matrix.of fun i j => eval (x s) (pderiv j (pivotSystem a b c r i))
  let v := fun i => eval (x s) (monomial (a i) (c i))
  have hJ : J * Matrix.diagonal (x s) =
      Matrix.diagonal v * Matrix.of (fun i j => (a i j : K)) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    change eval (x s) _ * x s j = eval (x s) _ * (a i j : K)
    rw [← show eval (x s) (X j) = x s j from eval_X j, ← map_mul]
    simp only [pivotSystem, map_add, map_sum, add_mul, Finset.sum_mul,
      logDerivative, hb, mul_zero, map_zero, Finset.sum_const_zero, add_zero, eval_monomial]
    ring
  have hv : ∀ i, v i ≠ 0 := by
    intro i
    simp only [v, eval_monomial, Finsupp.prod]
    exact mul_ne_zero (hc i) (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hn s j))
  have hd : (J * Matrix.diagonal (x s)).det ≠ 0 := by
    rw [hJ, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hv i) ha
  rw [Matrix.det_mul] at hd
  exact left_ne_zero_of_mul hd

#print axioms frobeniusFiber
#print axioms pivotFamily
end Universal.Frequency
