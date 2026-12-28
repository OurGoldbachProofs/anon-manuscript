import GraphReconstructionDeckAndAlgebraicSystems.GrdEdgeMask
import GraphReconstructionDeckAndAlgebraicSystems.GrdVertex

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] [DecidableEq V]

theorem edgeCardMark_average (A : EdgeFamily V) (f : Set (V × EdgeFamily V) → ℤ) :
    (∑ v, ∑ p : Equiv.Perm V, f (edgeCardMark (edgeMove p A) v)) =
      ((Fintype.card V).factorial : ℤ) * ∑ v, f (edgeCardMark A v) := by
  have he (p : Equiv.Perm V) :
      (∑ v, f (edgeCardMark (edgeMove p A) v)) = ∑ v, f (edgeCardMark A v) := by
    rw [← Equiv.sum_comp p]
    simp only [edgeCardMark_move]
  rw [Finset.sum_comm]
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

theorem edgeCardMark_sum {A B : EdgeFamily V} (h : edgePile A = edgePile B)
    (ha : ∀ v, 0 < edgeDegree A v) (hb : ∀ v, 0 < edgeDegree B v)
    (f : Set (V × EdgeFamily V) → ℤ) :
    (∑ v, f (edgeCardMark A v)) = ∑ v, f (edgeCardMark B v) := by
  have hc : ((Fintype.card V).factorial : ℤ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  apply mul_left_cancel₀ hc
  rw [← edgeCardMark_average, ← edgeCardMark_average]
  exact Finset.sum_congr rfl fun v _ => edgeAway_transfer h ha hb v (fun U => f (edgeMark v U))

theorem edgeCardMark_match {A B : EdgeFamily V} (h : edgePile A = edgePile B)
    (ha : ∀ v, 0 < edgeDegree A v) (hb : ∀ v, 0 < edgeDegree B v) :
    ∃ p : Equiv.Perm V, ∀ v, edgeCardMark A v = edgeCardMark B (p v) := by
  classical
  apply fiberPermutation
  intro t
  have he := edgeCardMark_sum h ha hb (fun z => if z = t then (1 : ℤ) else 0)
  rw [Finset.sum_boole, Finset.sum_boole] at he
  exact_mod_cast he

end GraphReconstructionDeckAndAlgebraicSystems
