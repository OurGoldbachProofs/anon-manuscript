import ErdosHajnalBlockadesAndSixVertexSystems.EhbDLeaf
import ErdosHajnalBlockadesAndSixVertexSystems.EhbDChase
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- A graph with a distinguished tip. -/
structure PointedGraph where
  V : Type
  G : SimpleGraph V
  tip : V

def prolong (B : PointedGraph) : ℕ → PointedGraph
  | 0 => B
  | t+1 =>
    let C := prolong B t
    ⟨Option C.V, addEnd C.G C.tip, none⟩

variable (B : PointedGraph)

theorem prolong_size [Finite B.V] (t : ℕ) :
    Finite (prolong B t).V ∧ Nat.card (prolong B t).V = Nat.card B.V + t := by
  induction t with
  | zero => exact ⟨inferInstanceAs (Finite B.V), rfl⟩
  | succ t ih =>
    have := ih.1
    let _ := Fintype.ofFinite (prolong B t).V
    change Finite (Option (prolong B t).V) ∧ Nat.card (Option (prolong B t).V) = _
    refine ⟨inferInstance, ?_⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card, ih.2, Nat.add_assoc]

theorem prolong_prime (prime : IsPrime B.G) (leaf : EndLeaf B.G B.tip) (t : ℕ) :
    IsPrime (prolong B t).G ∧ EndLeaf (prolong B t).G (prolong B t).tip := by
  induction t with
  | zero => exact ⟨prime, leaf⟩
  | succ t ih => exact ⟨prime_addEnd ih.1 ih.2, new_end ih.2⟩

theorem prolong_trapped (h : Trapped B.G) (t : ℕ) : Trapped (prolong B t).G := by
  induction t with
  | zero => exact h
  | succ t ih => exact trapped_up (endInclusion _ (prolong B t).tip) ih

end Ehb
