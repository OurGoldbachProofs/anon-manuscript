module

public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Matrix SimpleGraph
namespace StructuralGraphsAndMatroidFlow
namespace Spectral

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma rankTrace {P : Matrix V V ℝ} (h : P * P = P) :
    ∃ m : ℕ, P.trace = m := by
  have he : IsIdempotentElem (Matrix.toLinAlgEquiv' P) := by
    change Matrix.toLinAlgEquiv' P * Matrix.toLinAlgEquiv' P = _
    rw [← map_mul, h]
  refine ⟨Module.finrank ℝ (Matrix.toLinAlgEquiv' P).range, ?_⟩
  rw [← Matrix.trace_toLin'_eq P]
  exact (LinearMap.IsIdempotentElem.isProj_range _ he).trace

/-- Spectral projection onto the positive root in the zero-sum subspace. -/
theorem projectTrace (Q B : Matrix V V ℝ) (s : ℝ) (hs : 0 < s)
    (hQ : Q * Q = Q) (hl : Q * B = B) (hr : B * Q = B)
    (hB : B * B = (s^2) • Q) :
    ∃ m : ℕ, (2 * (m : ℝ) - Q.trace) * s = B.trace := by
  let P := (2 : ℝ)⁻¹ • (Q + s⁻¹ • B)
  have hp : P * P = P := by
    simp only [P, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      hQ, hl, hr, hB, smul_add]
    simp only [smul_smul]
    rw [show (2 : ℝ)⁻¹ * (s⁻¹ * (2⁻¹ * (s⁻¹ * s ^ 2))) = 2⁻¹ * 2⁻¹ by field_simp]
    module
  obtain ⟨m, hm⟩ := rankTrace hp
  refine ⟨m, ?_⟩
  rw [← hm]
  simp only [P, trace_smul, trace_add, smul_eq_mul]
  field_simp
  ring

omit [DecidableEq V] in
lemma allOnes_mul (J : Matrix V V ℝ) (h : ∀ i j, J i j = 1) :
    J * J = (Fintype.card V : ℝ) • J := by
  ext
  simp [Matrix.mul_apply, h]

lemma quadraticAdjacency {G : SimpleGraph V} [DecidableRel G.Adj]
    {d l : ℕ} (h : G.IsSRGWith (Fintype.card V) d l 1) {t : ℝ}
    (ht : t = 1 - (l : ℝ)) :
    G.adjMatrix ℝ * G.adjMatrix ℝ = ((d : ℝ) - 1) • (1 : Matrix V V ℝ) -
      t • G.adjMatrix ℝ + Matrix.of (fun _ _ => 1) := by
    rw [← pow_two, h.matrix_eq, ht,
      ← Nat.cast_smul_eq_nsmul ℝ d, ← Nat.cast_smul_eq_nsmul ℝ l, one_smul]
    ext i j
    by_cases eq : i = j
    · subst j
      simp
    · by_cases ha : G.Adj i j <;>
        simp [SimpleGraph.adjMatrix_apply, compl_adj, eq, ha]

set_option maxHeartbeats 800000 in
/-- The multiplicity equation for the two nonprincipal eigenvalues. -/
theorem multiplicity [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d l : ℕ} (h : G.IsSRGWith (Fintype.card V) d l 1)
    (s t : ℝ) (ht : t = 1 - (l : ℝ)) (hs : 0 < s)
    (hsq : s ^ 2 = 4 * ((d : ℝ) - 1) + t^2) :
    ∃ m : ℕ, (2 * (m : ℝ) - ((Fintype.card V : ℝ) - 1)) * s =
      t * ((Fintype.card V : ℝ) - 1) - 2 * d := by
  let A := G.adjMatrix ℝ
  let J : Matrix V V ℝ := Matrix.of fun _ _ => 1
  let n : ℝ := Fintype.card V
  have hn : n ≠ 0 := by unfold n; positivity
  have hJ : J * J = n • J := allOnes_mul _ (fun _ _ => rfl)
  have htj : J.trace = n := by simp [trace, J, n]
  have hA : A * J = (d : ℝ) • J := by
    ext i j
    simp [A, J, G.adjMatrix_mul_apply, h.regular i]
  have hA' : J * A = (d : ℝ) • J := by
    ext i j
    simp [A, J, G.mul_adjMatrix_apply, h.regular j]
  have haa : A * A = ((d : ℝ) - 1) • (1 : Matrix V V ℝ) - t • A + J :=
    quadraticAdjacency h ht
  let Q := 1 - n⁻¹ • J
  have hjq : J * Q = 0 := by
    simp only [Q, Matrix.mul_sub, Matrix.mul_smul, hJ, Matrix.mul_one,
      smul_smul, inv_mul_cancel₀ hn, one_smul, sub_self]
  have hqq : Q * Q = Q := by
    calc
      _ = ((1 : Matrix V V ℝ) - n⁻¹ • J) * Q := rfl
      _ = Q := by rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hjq, smul_zero, sub_zero]
  have haq : Q * A = A * Q := by
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hA, hA']
  let T := A * Q
  have htq : T * Q = T := by rw [show T = A * Q from rfl, Matrix.mul_assoc, hqq]
  have hqt : Q * T = T := by
    change Q * (A * Q) = _
    rw [← Matrix.mul_assoc, haq]
    exact htq
  have htt : T * T = ((d : ℝ) - 1) • Q - t • T := by
    calc
      _ = A * T := by
        change A * Q * T = _
        rw [Matrix.mul_assoc, hqt]
      _ = A * A * Q := (Matrix.mul_assoc _ _ _).symm
      _ = _ := by
        rw [haa, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
          hjq, add_zero]
  let B := (2 : ℝ) • T + t • Q
  have hb : B * B = (s^2) • Q := by
    simp only [B, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, htq, hqt, htt,
      hqq, hsq]
    module
  have hbq : B * Q = B := by simp only [B, Matrix.add_mul, Matrix.smul_mul, htq, hqq]
  have hqb : Q * B = B := by simp only [B, Matrix.mul_add, Matrix.mul_smul, hqt, hqq]
  obtain ⟨m, hm⟩ := projectTrace Q B s hs hqq hqb hbq hb
  have htQ : Q.trace = n - 1 := by
    simp only [Q, trace_sub, trace_smul, trace_one, htj, smul_eq_mul, inv_mul_cancel₀ hn]
    rfl
  have htT : T.trace = -(d : ℝ) := by
    simp only [T, Q, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hA, trace_sub, trace_smul,
      htj, smul_eq_mul, A, trace_adjMatrix]
    field_simp
    ring
  refine ⟨m, ?_⟩
  simp only [B, trace_add, trace_smul, htT, htQ, smul_eq_mul] at hm
  change (2 * (m : ℝ) - (n - 1)) * s = _
  rw [hm]
  unfold n
  ring

end Spectral
end StructuralGraphsAndMatroidFlow
