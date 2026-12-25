import PoissonMaster.GaussianPairing
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Algebra.Order.Antidiag.Pi

/-! Independent standard normals on finitely many bins. Occupation numbers index
the symmetric tensors, so repeated visits to the same bin are allowed. -/
namespace PoissonMaster
namespace Gaussian
open ProbabilityTheory MeasureTheory Finset
noncomputable section
set_option maxHeartbeats 600000

def law (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 1)

variable {ι : Type*} [Fintype ι]

def wick (a : ι → ℕ) (x : ι → ℝ) := ∏ i, He (a i) (x i)

def multiFact (a : ι → ℕ) := ∏ i, ((a i).factorial : ℝ)

theorem multiFact_pos (a : ι → ℕ) : 0 < multiFact a :=
  prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos (a i)

theorem wick_integrable (a b : ι → ℕ) :
    Integrable (fun x => wick a x * wick b x) (law ι) := by
  unfold wick law
  simp only [← prod_mul_distrib]
  exact Integrable.fintype_prod (f := fun i x => He (a i) x * He (b i) x)
    (fun i => integrable_pair _ _)

theorem wick_pairing (a b : ι → ℕ) [DecidableEq (ι → ℕ)] :
    (∫ x, wick a x * wick b x ∂law ι) = if a=b then multiFact a else 0 := by
  unfold wick law
  simp only [← prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (E := fun _ : ι => ℝ)
    (fun i x => He (a i) x * He (b i) x)]
  change (∏ i, ∫ x, He (a i) x * He (b i) x ∂standard) = _
  simp only [pairing]
  by_cases h : a=b
  · simp [h,multiFact]
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ : ∃ i, a i ≠ b i := not_forall.mp (fun H => h (funext H))
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

variable [DecidableEq ι]

def up (k : ι) (b : ι → ℕ) (i : ι) := b i + if i=k then 1 else 0

def down (k : ι) (b : ι → ℕ) (i : ι) := b i - if i=k then 1 else 0

theorem degree_up (k : ι) (b : ι → ℕ) : ∑ i, up k b i = (∑ i, b i) + 1 := by
  simp [up,sum_add_distrib]

theorem degree_down (k : ι) (b : ι → ℕ) : ∑ i, down k b i ≤ ∑ i, b i :=
  sum_le_sum fun _ _ => Nat.sub_le _ _

theorem single_raise (n : ℕ) (x : ℝ) :
    x * He n x = He (n+1) x + n * He (n-1) x := by
  cases n with
  | zero => simp [He_one,He_zero]
  | succ n => rw [He_next,Nat.cast_succ,Nat.add_sub_cancel,sub_add_cancel]

theorem wick_raise (k : ι) (b : ι → ℕ) (x : ι → ℝ) :
    x k * wick b x = wick (up k b) x + b k * wick (down k b) x := by
  have hu : (∏ i ∈ univ.erase k, He (up k b i) (x i)) =
      ∏ i ∈ univ.erase k, He (b i) (x i) :=
    prod_congr rfl fun i hi => by simp [up,(mem_erase.mp hi).1]
  have hd : (∏ i ∈ univ.erase k, He (down k b i) (x i)) =
      ∏ i ∈ univ.erase k, He (b i) (x i) :=
    prod_congr rfl fun i hi => by simp [down,(mem_erase.mp hi).1]
  unfold wick
  rw [← mul_prod_erase _ _ (mem_univ k),← mul_prod_erase univ (fun i =>
    He (up k b i) (x i)) (mem_univ k),← mul_prod_erase univ (fun i =>
    He (down k b i) (x i)) (mem_univ k),hu,hd,← mul_assoc,single_raise]
  simp only [show up k b k=b k+1 by simp [up],show down k b k=b k-1 by simp [down]]
  ring

theorem insertion_integrable (a b : ι → ℕ) (k : ι) :
    Integrable (fun x => wick a x * (x k * wick b x)) (law ι) := by
  simp only [wick_raise,mul_add,mul_left_comm (wick a _) (b k:ℝ)]
  exact (wick_integrable a (up k b)).add
    ((wick_integrable a (down k b)).const_mul (b k:ℝ))

theorem wick_insertion (a b : ι → ℕ) (k : ι) :
    (∫ x, wick a x * (x k * wick b x) ∂law ι) =
      (if a=up k b then multiFact a else 0) +
      b k * (if a=down k b then multiFact a else 0) := by
  simp only [wick_raise,mul_add,mul_left_comm (wick a _) (b k:ℝ)]
  rw [integral_add (wick_integrable _ _) ((wick_integrable _ _).const_mul _),
    integral_const_mul,wick_pairing,wick_pairing]

theorem insertion_up (a b : ι → ℕ) (k : ι) (h : (∑ i, b i) < ∑ i, a i) :
    (∫ x, wick a x * (x k * wick b x) ∂law ι) =
      if a=up k b then multiFact a else 0 := by
  have ne : a ≠ down k b := by
    rintro rfl
    exact (degree_down k b).not_gt h
  rw [wick_insertion,ite_eq_right ne,mul_zero,add_zero]

end
end Gaussian
end PoissonMaster
