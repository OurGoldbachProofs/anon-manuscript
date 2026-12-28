import LabuteMildnessAndTameGaloisSystems.LmtCutSystem

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A B F : Type} [Field F]

def SignedKernel (L S : A → B → F) (x : A → F) (y : B → F) (z : F) : Prop :=
  ∀ i j, L i j * (x i - y j) + S i j * z = 0

def RealRigid (L S : A → B → F) : Prop :=
  ∀ x y z, SignedKernel L S x y z → z = 0 ∧ ∀ i j, x i = y j

def ConnectedCut (L : A → B → F) : Prop :=
  ∀ (x : A → F) (y : B → F), (∀ i j, L i j ≠ 0 → x i = y j) → ∀ i j, x i = y j

theorem connected_of_real {L S : A → B → F} (h : RealRigid L S) : ConnectedCut L := by
  intro x y e
  refine (h x y 0 ?_).2
  intro i j
  by_cases t : L i j = 0
  · simp [t]
  · simp [e i j t]

theorem sign_forces {L S : A → B → F} (h : ConnectedCut L) {a : A} {b : B}
    (hz : L a b = 0) (hs : S a b ≠ 0) : RealRigid L S := by
  intro x y z k
  have w := k a b
  rw [hz,zero_mul,zero_add] at w
  have et := (mul_eq_zero.mp w).resolve_left hs
  refine ⟨et,h x y ?_⟩
  intro i j ne
  have m := k i j
  rw [et,mul_zero,add_zero] at m
  exact sub_eq_zero.mp ((mul_eq_zero.mp m).resolve_left ne)

end LabuteMildnessAndTameGaloisSystems

end
