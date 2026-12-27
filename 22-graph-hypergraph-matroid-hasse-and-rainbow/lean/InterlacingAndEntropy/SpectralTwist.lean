module

public import InterlacingAndEntropy.SpectralHalf
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Spectral
open Matrix Module Finset WithLp

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable {A : Matrix V V ℝ}

open scoped Kronecker

theorem anticommuting_square {B : Matrix V V ℝ} {a b : ℝ}
    (hA : A ^ 2 = a • (1 : Matrix V V ℝ)) (hB : B ^ 2 = b • (1 : Matrix V V ℝ))
    (hc : A * B + B * A = 0) : (A + B)^2 = (a+b) • (1 : Matrix V V ℝ) := by
  rw [sq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ← sq, ← sq,
    ← add_assoc, add_assoc _ (A * B), hc, add_zero, hA, hB, add_smul]

omit [DecidableEq V] in
theorem support_trace (G : SimpleGraph V) [DecidableRel G.Adj]
    (hw : ∀ i j, |A i j| ≤ if G.Adj i j then 1 else 0) : A.trace = 0 := by
  apply sum_eq_zero
  intro i _
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  simpa using hw i i

/-- Two signed directions on a common vertex set, with no tensor hypotheses. -/
theorem anticommuting_degree (G : SimpleGraph V) [DecidableRel G.Adj] {B : Matrix V V ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    {a b : ℝ} (ha : A ^ 2 = a • (1 : Matrix V V ℝ)) (hb : B ^ 2 = b • (1 : Matrix V V ℝ))
    (hc : A * B + B * A = 0) (hp : 0 < a + b)
    (hw : ∀ i j, |(A+B) i j| ≤ if G.Adj i j then 1 else 0)
    (s : Finset V) (h : Fintype.card V < 2 * #s) :
    Real.sqrt (a+b) ≤ (G.induce (s : Set V)).maxDegree :=
  half_degree G (hA.add hB) hw hp (anticommuting_square ha hb hc) (support_trace G hw) s h

variable {B : Matrix W W ℝ}

def twist (A : Matrix V V ℝ) (B : Matrix W W ℝ) (c : V → ℝ) :=
  A ⊗ₖ (1 : Matrix W W ℝ) + (diagonal c) ⊗ₖ B

omit [Fintype V] [Fintype W] in
theorem twist_symmetric (hA : A.IsHermitian) (hB : B.IsHermitian) (c : V → ℝ) :
    (twist A B c).IsHermitian := by
  unfold IsHermitian twist
  rw [conjTranspose_add, conjTranspose_kronecker, conjTranspose_kronecker, hA.eq, hB.eq,
    (isHermitian_diagonal c).eq, conjTranspose_one]

theorem twist_square {a b : ℝ} (ha : A ^ 2 = a • (1 : Matrix V V ℝ))
    (hb : B ^ 2 = b • (1 : Matrix W W ℝ)) (c : V → ℝ) (hu : ∀ i, |c i| = 1)
    (hc : A * diagonal c + diagonal c * A = 0) :
    twist A B c ^ 2 = (a+b) • (1 : Matrix (V × W) (V × W) ℝ) := by
  apply anticommuting_square
  · rw [sq, ← mul_kronecker_mul, ← sq, ha, Matrix.one_mul, smul_kronecker, one_kronecker_one]
  · have hd : diagonal c * diagonal c = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      rw [← sq, ← sq_abs, hu i, one_pow]
    rw [sq, ← mul_kronecker_mul, ← sq B, hb, hd, kronecker_smul, one_kronecker_one]
  · rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      ← add_kronecker, hc, zero_kronecker]

variable (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem diagonal_twist (hw : ∀ i j, |A i j| = if G.Adj i j then 1 else 0)
    (c : V → ℝ) (hc : ∀ i j, G.Adj i j → c j = -c i) :
    A * diagonal c + diagonal c * A = 0 := by
  ext i j
  rw [Matrix.add_apply, diagonal_mul, mul_diagonal, Matrix.zero_apply]
  by_cases h : G.Adj i j
  · rw [hc i j h]
    ring
  · have h0 : A i j = 0 := abs_eq_zero.mp (by rw [hw, ite_eq_right h])
    simp [h0]

omit [Fintype V] [Fintype W] in
theorem twist_weight [DecidableRel (G □ H).Adj]
    (hw : ∀ i j, |A i j| = if G.Adj i j then 1 else 0)
    (hv : ∀ i j, |B i j| = if H.Adj i j then 1 else 0)
    (c : V → ℝ) (hu : ∀ i, |c i| = 1) (x y : V × W) :
    |twist A B c x y| = if (G □ H).Adj x y then 1 else 0 := by
  obtain ⟨i, j⟩ := x
  obtain ⟨k, l⟩ := y
  have ha : A i i = 0 := abs_eq_zero.mp (by simp [hw])
  by_cases hik : i = k
  · subst k
    simp [twist, ha, abs_mul, hu, hv]
  · by_cases hjl : j = l
    · subst l
      simp [twist, hik, hw]
    · simp [twist, Matrix.one_apply_ne hjl, hik, hjl]

/-- A bipartite sign on the first factor grades the second direction. -/
theorem cartesian_degree [DecidableRel (G □ H).Adj]
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    {a b : ℝ} (ha : A ^ 2 = a • (1 : Matrix V V ℝ)) (hb : B ^ 2 = b • (1 : Matrix W W ℝ))
    (hp : 0 < a+b)
    (hw : ∀ i j, |A i j| = if G.Adj i j then 1 else 0)
    (hv : ∀ i j, |B i j| = if H.Adj i j then 1 else 0)
    (c : V → ℝ) (hu : ∀ i, |c i| = 1) (hc : ∀ i j, G.Adj i j → c j = -c i)
    (s : Finset (V × W)) (h : Fintype.card (V × W) < 2 * #s) :
    Real.sqrt (a+b) ≤ ((G □ H).induce (s : Set (V × W))).maxDegree := by
  have htw := fun i j => (twist_weight G H hw hv c hu i j).le
  exact half_degree _ (twist_symmetric hA hB c) htw hp
    (twist_square ha hb c hu (diagonal_twist G hw c hc)) (support_trace _ htw) s h

end InterlacingAndEntropy.Spectral
