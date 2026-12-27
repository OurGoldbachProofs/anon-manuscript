import SerreConjectureIITrialityAndExceptional.SctRootReflection
import SerreConjectureIITrialityAndExceptional.SctSimpleRoots
import SerreConjectureIITrialityAndExceptional.SctRootCount

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace SerreConjectureIITrialityAndExceptional.E8

abbrev Root := {x : Vec // IsRoot x}

theorem symmetric (x y : Vec) : dot x y = dot y x := by
  simp only [dot, mul_comm]

theorem dotSub (x y z : Vec) (k : ℤ) :
    dot (x - k • y) z = dot x z - k * dot y z := by
  simp only [dot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, mul_assoc,
    Finset.sum_sub_distrib, Finset.mul_sum]

theorem dotFlip (x y : Root) :
    dot (reflection x.val y.val) y.val = - dot x.val y.val := by
  rw [reflection,dotSub,((lattice _).mp y.property).1]
  have h := dotFour x.property y.property
  omega

theorem involutive (y : Root) :
    Function.Involutive (fun x : Root => (⟨reflection x.val y.val,closed x.property y.property⟩ : Root)) := by
  intro x
  apply Subtype.ext
  change reflection (reflection x.val y.val) y.val = x.val
  rw [reflection, dotFlip,reflection]
  have h := dotFour x.property y.property
  rw [show -dot x.val y.val / 4 = -(dot x.val y.val / 4) by omega, neg_smul, sub_neg_eq_add,
    sub_add_cancel]

def mirror (y : Root) : Equiv.Perm Root := (involutive y).toPerm

def weyl : Subgroup (Equiv.Perm Root) := Subgroup.closure (Set.range mirror)

theorem mirrorDot (u x y : Root) :
    dot (mirror u x).val (mirror u y).val = dot x.val y.val := by
  change dot (reflection x.val u.val) (reflection y.val u.val) = _
  unfold reflection
  rw [dotSub, symmetric x.val, dotSub, symmetric u.val (_ - _), dotSub,
    ((lattice _).mp u.property).1, symmetric y.val x.val, symmetric u.val]
  have h := Int.mul_ediv_cancel' (dotFour x.property u.property)
  have g := Int.mul_ediv_cancel' (dotFour y.property u.property)
  linear_combination (dot y.val u.val / 4) * h + (dot x.val u.val / 4) * g

theorem preserves {g : Equiv.Perm Root} (h : g ∈ weyl) (x y : Root) :
    dot (g x).val (g y).val = dot x.val y.val := by
  induction h using Subgroup.closure_induction generalizing x y with
  | mem g hg =>
    obtain ⟨z,rfl⟩ := hg
    exact mirrorDot z x y
  | one => rfl
  | mul f g _ _ hf hg => exact (hf _ _).trans (hg x y)
  | inv g _ hg =>
    have q := hg (g.symm x) (g.symm y)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at q
    exact q.symm

end SerreConjectureIITrialityAndExceptional.E8
