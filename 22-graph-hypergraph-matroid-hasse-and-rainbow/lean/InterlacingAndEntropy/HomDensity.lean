module
public import InterlacingAndEntropy.CycleAndBox
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace InterlacingAndEntropy.Density

open Matrix Finset
variable {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]

omit [Nonempty V] in
theorem walk_power (A : Matrix V V ℝ) (k : ℕ) (i j : V) :
    walk A k i j = (A ^ k) i j := by
  induction k generalizing i with
  | zero => simp [walk, Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact sum_congr rfl (fun a _ => congrArg (A i a * ·) (ih a))

theorem cycle_trace (A : Matrix V V ℝ) (hs : A.IsSymm) (k : ℕ) :
    evenCycle A k = (A ^ (2*k)).trace / (Fintype.card V : ℝ) ^ (2*k) := by
  let n := (Fintype.card V : ℝ)
  have hn : n ≠ 0 := by unfold n; positivity
  let B := n⁻¹ • A
  have hB : Bᵀ = B := by simp [B, hs.eq]
  have hw (i j : V) : walk (normKernel A) k i j = (B ^ k) i j := by
    have he : normKernel A = (fun i j => B i j) := by ext i j; simp [B, n, normKernel, div_eq_inv_mul]
    rw [he]
    exact walk_power B k i j
  have ht : (B ^ (2*k)).trace = ∑ i, ∑ j, ((B^k) i j)^2 := by
    rw [two_mul, pow_add, Matrix.trace]
    apply sum_congr rfl
    intro i _
    rw [Matrix.diag_apply, Matrix.mul_apply]
    apply sum_congr rfl
    intro j _
    rw [← Matrix.transpose_apply (B^k) i j, Matrix.transpose_pow, hB, sq]
  have he : evenCycle A k = (B ^ (2*k)).trace := by
    rw [ht]
    simp only [evenCycle, mean, hw, mul_pow, ← mul_sum, div_eq_mul_inv, ← sum_mul]
    change (n^2 * ∑ i, ∑ j, ((B ^ k) i j)^2) * n⁻¹ * n⁻¹ = _
    field_simp
  rw [he]
  unfold B n
  rw [smul_pow, trace_smul, smul_eq_mul, inv_pow, div_eq_inv_mul]

def edgeDensity (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  2 * (G.edgeFinset.card : ℝ) / (Fintype.card V)^2

variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] [Nonempty V] in
theorem graph_mean : mean (fun i => mean (G.adjMatrix ℝ i)) = edgeDensity G := by
  have hd (i : V) : (∑ j, G.adjMatrix ℝ i j) = G.degree i := by
    simp only [SimpleGraph.adjMatrix_apply]
    exact (G.degree_eq_sum_if_adj i).symm
  simp only [mean, hd, div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum,
    G.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat, edgeDensity]
  ring

omit [DecidableEq V] [Nonempty V] [Fintype V] in
theorem adj_nonneg (i j : V) : 0 ≤ G.adjMatrix ℝ i j := by
  rw [SimpleGraph.adjMatrix_apply]
  split <;> simp

omit [DecidableEq V] in
theorem graph_trees (t : Tree) :
    edgeDensity G ^ edges t ≤ mean (rooted (normKernel (G.adjMatrix ℝ)) t) := by
  rw [← graph_mean]
  exact trees _ (adj_nonneg G) (fun i j => (G.isSymm_adjMatrix (α := ℝ)).apply j i) t

omit [DecidableEq V] in
theorem graph_biclique (s t : ℕ) :
    edgeDensity G ^ (s*t) ≤ biclique (G.adjMatrix ℝ) s t := by
  rw [← graph_mean]
  exact complete_bipartite _ (adj_nonneg G) _ _

theorem graph_cycles (k : ℕ) :
    edgeDensity G ^ (2*k) ≤ ((G.adjMatrix ℝ)^(2*k)).trace / (Fintype.card V : ℝ)^(2*k) := by
  rw [← graph_mean, ← cycle_trace _ (G.isSymm_adjMatrix (α := ℝ))]
  exact cycles _ (adj_nonneg G) (fun i j => (G.isSymm_adjMatrix (α := ℝ)).apply j i) _

end InterlacingAndEntropy.Density
