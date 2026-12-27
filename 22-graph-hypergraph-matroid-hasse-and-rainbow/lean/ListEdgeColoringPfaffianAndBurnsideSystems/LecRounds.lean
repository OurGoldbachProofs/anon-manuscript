import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

/-- Name each factor by the partner of the distinguished vertex at infinity.
The diagonal entry at i represents the edge from i to infinity. -/
def Rounds (V : Type) :=
  {c : V → Equiv.Perm V // (∀ i, c i i = i) ∧ ∀ i j, c i j = c j i}

namespace Rounds

variable {V W U : Type}

instance [Fintype V] [DecidableEq V] : Fintype (Rounds V) := by
  classical
  unfold Rounds
  infer_instance

def row (c : Rounds V) (i : V) := c.val i

@[simp] theorem diag (c : Rounds V) (i : V) : c.row i i = i := c.property.1 i

theorem flip (c : Rounds V) (i j : V) : c.row i j = c.row j i := c.property.2 i j

@[ext] theorem ext {c d : Rounds V} (h : ∀ i j, c.row i j = d.row i j) : c = d := by
  apply Subtype.ext
  funext i
  exact Equiv.ext (h i)

def rename (e : V ≃ W) (c : Rounds V) : Rounds W :=
  ⟨fun i => e.permCongr (c.row (e.symm i)), by
    constructor
    · intro i
      change e (c.row (e.symm i) (e.symm i)) = i
      rw [diag, Equiv.apply_symm_apply]
    intro i j
    exact congrArg e (c.flip _ _)⟩

@[simp] theorem rename_apply (e : V ≃ W) (c : Rounds V) (i j : V) :
    (rename e c).row (e i) (e j) = e (c.row i j) := by
  change e (c.row (e.symm (e i)) (e.symm (e j))) = _
  simp

theorem rename_comp (e : V ≃ W) (f : W ≃ U) (c : Rounds V) :
    rename f (rename e c) = rename (e.trans f) c := rfl

def transport (e : V ≃ W) : Rounds V ≃ Rounds W where
  toFun := rename e
  invFun := rename e.symm
  left_inv c := by ext i j; change e.symm (e (c.row (e.symm (e i)) (e.symm (e j)))) = _; simp
  right_inv c := by ext i j; change e (e.symm (c.row (e (e.symm i)) (e (e.symm j)))) = _; simp

theorem fixed_iff (e : Equiv.Perm V) (c : Rounds V) :
    rename e c = c ↔ ∀ i j, c.row (e i) (e j) = e (c.row i j) := by
  constructor
  · intro h i j
    exact (congrArg (fun a : Rounds V => a.row (e i) (e j)) h).symm.trans (rename_apply e c i j)
  intro h
  ext i j
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  rw [rename_apply, h]

variable [DecidableEq V] [Fintype V] [DecidableEq W] [Fintype W]

def weight (c : Rounds V) : ℤ := ∏ i, (Equiv.Perm.sign (c.row i) : ℤ)

def signed (V : Type) [DecidableEq V] [Fintype V] : ℤ := ∑ c : Rounds V, weight c

theorem weight_rename (e : V ≃ W) (c : Rounds V) : weight (rename e c) = weight c := by
  unfold weight
  refine Fintype.prod_equiv e.symm _ _ fun x => ?_
  exact congrArg (fun u : ℤˣ => (u : ℤ)) (Equiv.Perm.sign_permCongr e (c.row (e.symm x)))

theorem signed_congr (e : V ≃ W) : signed V = signed W :=
  Fintype.sum_equiv (transport e) _ _ fun c => (weight_rename e c).symm

end Rounds

end Lec
