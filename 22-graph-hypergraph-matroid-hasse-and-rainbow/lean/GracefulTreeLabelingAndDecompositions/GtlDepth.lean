import GracefulTreeLabelingAndDecompositions.GtlFanGraph
import GracefulTreeLabelingAndDecompositions.GtlPotential

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
variable {m n : ℕ} {f : V → ℕ} {g : W → ℕ} {c : W → Fin 2}

variable [DecidableEq W] [DecidableRel H.Adj]

def depth (H : SimpleGraph W) [DecidableRel H.Adj] (a x : W) : ℕ :=
  if x = a then 1 else if H.Adj a x then 2 else 3

theorem depth_le (a x : W) : depth H a x ≤ 3 := by
  unfold depth
  split_ifs <;> omega

theorem depth_step (a : W) : UnitStep H (depth H a) := by
  intro x y e
  have := e.symm
  unfold depth gap
  split_ifs <;> grind

def potential (H : SimpleGraph W) [DecidableRel H.Adj] (a : W) (m : ℕ) :
    Option (Fin (m+2) × W) → ℕ
  | none => 3
  | some (i,x) => if i = 0 then 3-depth H a x else 3+depth H a x

theorem bouquet_step (a : W) (m : ℕ) :
    UnitStep (bouquet H a (m+2)) (potential H a m) := by
  intro x y e
  rw [bouquet,SimpleGraph.fromEdgeSet_adj] at e
  rcases e.1 with ⟨i,_,l⟩|⟨⟨i,t⟩,⟨_,r⟩,l⟩
  · change s(none,some (i,a)) = s(x,y) at l
    rcases Sym2.eq_iff.mp l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp only [potential,depth,↓reduceIte,gap] <;> split <;> omega
  · induction t using Sym2.ind with
    | _ u v =>
      have h : H.Adj u v := r
      have p := depth_step a h
      have := depth_le (H := H) a u
      have := depth_le (H := H) a v
      change s(some (i,u),some (i,v)) = s(x,y) at l
      unfold gap at p
      rcases Sym2.eq_iff.mp l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        simp only [potential,gap] <;> split <;> omega

end GracefulTreeLabelingAndDecompositions
