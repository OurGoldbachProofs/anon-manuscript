import SerreConjectureIITrialityAndExceptional.SctPolarization

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreConjectureIITrialityAndExceptional.SymCompAlgebra

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (S : SymCompAlgebra K V)


def Isotropic : Prop := ∃ x, x ≠ 0 ∧ S.n x = 0

theorem nullPair (h : S.Isotropic) :
    ∃ x y, S.n x = 0 ∧ S.n y = 0 ∧ S.b x y = 1 := by
  obtain ⟨x,hx,hn⟩ := h
  obtain ⟨z,hz⟩ := not_forall.mp (mt (S.regular x) hx)
  let w := (S.b x z)⁻¹ • z
  have hw : S.b x w = 1 := by
    dsimp [w]
    rw [S.sym, S.scale, S.sym z x, inv_mul_cancel₀ hz]
  refine ⟨x,w + (-S.n w) • x,hn,?_,?_⟩
  · rw [S.polar, S.quad (-S.n w) x, hn, S.sym w, S.scale, hw]
    ring
  · rw [S.sym, S.linear, S.sym w, hw, S.scale, S.diag, hn]
    ring

def leftMap (x : V) : V →ₗ[K] V where
  toFun := S.mul x
  map_add' := S.addR x
  map_smul' r y := S.smulR r x y

theorem polarRight (x y z : V) :
    S.mul x (S.mul y z) + S.mul z (S.mul y x) = S.b x z • y := by
  have h := S.right (x + z) y
  rw [S.addR, S.addL, S.addR, S.addR, S.right, S.right, S.polar, add_smul, add_smul] at h
  apply sub_eq_zero.mp
  convert sub_eq_zero.mpr h using 1
  abel

end SerreConjectureIITrialityAndExceptional.SymCompAlgebra
