import LogRankSignedRectangleAndTensorSystems.LrsProtocol
import LogRankSignedRectangleAndTensorSystems.LrsSSum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y : Type}

noncomputable def leafCount (v : Bool) : ProtocolTree X Y → ℕ :=
  ProtocolTree.rec (motive := fun _ => ℕ) (fun w => if w = v then 1 else 0)
    (fun _ _ _ s t => s + t) (fun _ _ _ s t => s + t)

theorem leaf_capacity (p : ProtocolTree X Y) :
    leafCount true p + leafCount false p ≤ 2 ^ depth p := by
  induction p with
  | leaf v => cases v <;> simp [leafCount, depth]
  | row _ l r hl hr | col _ l r hl hr =>
    have a := hl.trans (Nat.pow_le_pow_right (by decide) (le_max_left (depth l) (depth r)))
    have b := hr.trans (Nat.pow_le_pow_right (by decide) (le_max_right (depth l) (depth r)))
    simp only [leafCount, depth, pow_succ] at a b ⊢
    omega

noncomputable def transcript (p : ProtocolTree X Y) (v : Bool) (a : Set X) (b : Set Y) :
    Matrix X Y ℝ :=
  Matrix.of fun x y => if output p x y = v then tile a b x y else 0

theorem transcript_sum (p : ProtocolTree X Y) (v : Bool) (a : Set X) (b : Set Y) :
    HasSumTiles (transcript p v a b) (leafCount v p) := by
  induction p generalizing a b with
  | leaf w =>
    by_cases e : w = v
    · simp only [leafCount, e, ite_true]
      exact ⟨fun _ => a, fun _ => b, by ext x y; simp [transcript, output]⟩
    · simp only [leafCount, e, ite_false]
      exact ⟨fun _ => a, fun _ => b, by ext x y; simp [transcript, output, e]⟩
  | row q l r hl hr =>
    have h := add_sumTiles (hl {x | x ∈ a ∧ q x = true} b) (hr {x | x ∈ a ∧ q x = false} b)
    rw [show transcript (.row q l r) v a b = transcript l v {x | x ∈ a ∧ q x = true} b +
      transcript r v {x | x ∈ a ∧ q x = false} b from by
        ext x y
        cases he : q x <;> simp [transcript, output, he, tile_apply, bit, Set.indicator] <;> split_ifs <;> grind]
    exact h
  | col q l r hl hr =>
    have h := add_sumTiles (hl a {y | y ∈ b ∧ q y = true}) (hr a {y | y ∈ b ∧ q y = false})
    rw [show transcript (.col q l r) v a b = transcript l v a {y | y ∈ b ∧ q y = true} +
      transcript r v a {y | y ∈ b ∧ q y = false} from by
        ext x y
        cases he : q y <;> simp [transcript, output, he, tile_apply, bit, Set.indicator] <;> split_ifs <;> grind]
    exact h

end LogRankSignedRectangleAndTensorSystems
