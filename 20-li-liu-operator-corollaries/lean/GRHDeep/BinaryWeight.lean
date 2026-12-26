module

/- Weighted analogues of GRHApplications.Circle (Apache-2.0). -/
public import GRHApplications.BinaryExceptional

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeep.Weighted
noncomputable section
open GRHPillars GRHApplications Finset

/-- A quadratic taper vanishing at both endpoints of the block. -/
def weight (N : ℕ) (x : ℝ) : ℝ := (x-N)*(6*N-x)/(10*(N:ℝ)^2)

def linearSum (N : ℕ) (β : ℝ) : ℂ := ∑ n ∈ block N, (weight N n : ℂ) * phase (n * β)

def model (N q a : ℕ) (α : ℝ) : ℂ := centre q a * linearSum N (α - (a:ℝ)/q)

def modelSquare (N : ℕ) (α : ℝ) : ℂ :=
  ∑ q ∈ Icc 1 (Nat.sqrt N), ∑ a ∈ residues q, model N q a α ^ 2

def modelMass (N : ℕ) (α : ℝ) : ℝ :=
  ∑ q ∈ Icc 1 (Nat.sqrt N), ∑ a ∈ residues q, ‖model N q a α‖ ^ 2

def primeSum (N : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ block N, (weight N n : ℂ) * primeWeight n * phase (n * α)

def mangoldt (N : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ block N, (weight N n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) * phase (n * α)

def totalMass (N : ℕ) (x : ℝ) : ℝ := ‖primeSum N x‖^2 + modelMass N x

def discrepancy (N : ℕ) (x : ℝ) : ℂ := modelSquare N x - primeSum N x ^ 2

theorem weight_range {N : ℕ} {x : ℝ} (hN : 16 ≤ N) (hl : (N:ℝ) ≤ x) (hu : x ≤ 6*N) :
    0 ≤ weight N x ∧ weight N x ≤ 1 := by
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  unfold weight
  have hd : 0 < 10*(N:ℝ)^2 := by positivity
  refine ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)) hd.le, ?_⟩
  rw [div_le_one hd]
  nlinarith only [sq_nonneg (2*x-7*N), sq_nonneg (N:ℝ)]

theorem weight_mem {N n : ℕ} (hN : 16 ≤ N) (hn : n ∈ block N) :
    0 ≤ weight N n ∧ weight N n ≤ 1 :=
  weight_range hN (by exact_mod_cast (mem_Icc.mp hn).1) (by exact_mod_cast (mem_Icc.mp hn).2)

theorem weight_lower {N n : ℕ} (hN : 16 ≤ N) (hl : 3*N ≤ 2*n) (hu : n ≤ 5*N) :
    1/20 ≤ weight N n := by
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (3:ℝ)*N ≤ 2*n := by exact_mod_cast hl
  have h2 : (n:ℝ) ≤ 5*N := by exact_mod_cast hu
  rw [weight, le_div_iff₀ (by positivity)]
  exact le_trans (b := (N:ℝ)/2 * N) (by linarith only)
    (mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith))

end
end GRHDeep.Weighted
