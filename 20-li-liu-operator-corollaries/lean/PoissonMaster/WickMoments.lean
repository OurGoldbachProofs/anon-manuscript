import PoissonMaster.WickIntegral
import PoissonMaster.WickLimit

/-! Passage from joint raw moments on a finite box of multi-indices to Wick
tests on that box. In particular the inserted column consumes one more power
in its own coordinate, independent of the number of other bins. -/
namespace PoissonMaster
namespace Gaussian
open ProbabilityTheory MeasureTheory Polynomial Filter Topology Finset
noncomputable section
set_option maxHeartbeats 600000

variable {ι : Type*} [Fintype ι]

theorem integrable_monomial (e : ι → ℕ) :
    Integrable (fun x : ι → ℝ => ∏ i, x i ^ e i) (law ι) := by
  unfold law
  refine Integrable.fintype_prod (f := fun i (x : ℝ) => x ^ e i) (fun i => ?_)
  exact integrable_pow_of_mem_interior_integrableExpSet (X := id) (by simp) _

theorem raw_product (e : ι → ℕ) :
    (∫ x, ∏ i, x i ^ e i ∂law ι) = ∏ i, ∫ x, x ^ e i ∂standard :=
  integral_fintype_prod_eq_prod (E := fun _ : ι => ℝ) (μ := fun _ => gaussianReal 0 1)
    (fun i x => x ^ e i)

theorem degree_pol (m : ℕ) : (pol m).natDegree ≤ m :=
  natDegree_map_le.trans (natDegree_hermite.le)

variable {κ : Type*} {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
    (W : WickSystem κ Ω) (Y : ∀ n, Ω n → ι → ℝ)

/-- Only finitely many joint moment limits are requested, with multiplicity
in each bin at most d i. The right side is a product of ordinary moments. -/
def Raw (d : ι → ℕ) : Prop := ∀ e : ι → ℕ, e ≤ d →
  Tendsto (fun n => W.mean n fun ω => ∏ i, (Y n ω i)^e i)
    atTop (𝓝 (∏ i, ∫ x, x ^ e i ∂standard))

theorem sum_expectation {α : Type*} (s : Finset α) (n : ℕ) (f : α → Ω n → ℝ) :
    W.mean n (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, W.mean n (f i) := by
  unfold WickSystem.mean
  simp only [mul_sum]
  rw [sum_comm]

theorem scale_expectation (c : ℝ) (n : ℕ) (f : Ω n → ℝ) :
    W.mean n (fun ω => c * f ω) = c * W.mean n f := by
  unfold WickSystem.mean
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable [DecidableEq ι]

theorem transfer (d : ι → ℕ) (h : Raw W Y d) (p : ι → ℝ[X])
    (hd : ∀ i, (p i).natDegree ≤ d i) :
    Tendsto (fun n => W.mean n fun ω => ∏ i, (p i).eval (Y n ω i))
      atTop (𝓝 (∫ x, ∏ i, (p i).eval (x i) ∂law ι)) := by
  let S := Fintype.piFinset fun i => range (d i + 1)
  let c := fun e : ι → ℕ => ∏ i, (p i).coeff (e i)
  have iden (x : ι → ℝ) :
      (∏ i, (p i).eval (x i)) = ∑ e ∈ S, c e * ∏ i, x i ^ e i := by
    have step (i : ι) := eval_eq_sum_range' (p := p i) (Nat.lt_succ_of_le (hd i)) (x i)
    simp only [step]
    rw [prod_univ_sum]
    exact sum_congr rfl fun e _ => prod_mul_distrib
  simp only [iden, sum_expectation, scale_expectation]
  rw [integral_finsetSum _ (fun e _ => (integrable_monomial e).const_mul (c e))]
  simp only [integral_const_mul,raw_product]
  refine tendsto_finsetSum _ fun e he => (h e ?_).const_mul _
  exact fun i => Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp he i))

theorem pair_limit (a b : ι → ℕ) (h : Raw W Y (a+b)) :
    Tendsto (fun n => W.mean n fun ω => wick a (Y n ω) * wick b (Y n ω))
      atTop (𝓝 (if a=b then multiFact a else 0)) := by
  rw [← wick_pairing]
  have hp (i : ι) : (pol (a i) * pol (b i)).natDegree ≤ (a+b) i :=
    natDegree_mul_le.trans (add_le_add (degree_pol _) (degree_pol _))
  simpa only [eval_mul,prod_mul_distrib,wick,He] using
    transfer W Y (a+b) h (fun i => pol (a i)*pol (b i)) hp

theorem insertion_limit (a b : ι → ℕ) (k : ι) (h : Raw W Y (a+up k b)) :
    Tendsto (fun n => W.mean n fun ω => wick a (Y n ω) * (Y n ω k * wick b (Y n ω)))
      atTop (𝓝 ((if a=up k b then multiFact a else 0) +
        b k * (if a=down k b then multiFact a else 0))) := by
  let v := fun i : ι => if i=k then (X : ℝ[X]) else 1
  have hv (x : ι → ℝ) : (∏ i, (v i).eval (x i)) = x k := by
    rw [prod_eq_single_of_mem k (mem_univ _)]
    · simp [v]
    · intro i _ hi
      simp [v,hi]
  have hp (i : ι) : (pol (a i) * (v i * pol (b i))).natDegree ≤ (a+up k b) i := by
    apply natDegree_mul_le.trans (add_le_add (degree_pol _) _)
    refine natDegree_mul_le.trans (add_le_add_right (degree_pol _) _ |>.trans ?_)
    by_cases he : i=k <;> simp [v,up,he,add_comm]
  rw [← wick_insertion]
  simpa only [eval_mul, prod_mul_distrib,hv,wick,He] using
    transfer W Y _ h (fun i => pol (a i) * (v i * pol (b i))) hp

end
end Gaussian
end PoissonMaster
