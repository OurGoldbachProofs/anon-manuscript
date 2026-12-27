import SerreConjectureIITrialityAndExceptional.SctMatrixCubic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000

namespace SerreConjectureIITrialityAndExceptional.Twisted

open HahnSeries


abbrev Slot := Fin 3 × Fin 3 × Fin 3
abbrev Residue := ZMod 7
instance seven : Fact (Nat.Prime 7) := ⟨by decide⟩
abbrev M := Tits.M Residue
abbrev Space := Tits.J M

def monomial (i j : Fin 3) : M :=
  Matrix.of fun r s => if r = s+i then (2 : Residue) ^ (j.val * s.val) else 0

def basis (u : Slot) : Space :=
  let m := monomial u.1 u.2.1
  if u.2.2 = 0 then (m,0,0) else if u.2.2 = 1 then (0,m,0) else (0,0,m)

def rows (A B C : M) : Residue :=
  A 0 0 * B 1 1 * C 2 2 - A 0 0 * B 1 2 * C 2 1 -
  A 0 1 * B 1 0 * C 2 2 + A 0 1 * B 1 2 * C 2 0 +
  A 0 2 * B 1 0 * C 2 1 - A 0 2 * B 1 1 * C 2 0

def tensor (A B C : Space) : Residue :=
  rows A.1 B.1 C.1 + rows A.2.1 B.2.1 C.2.1 + rows A.2.2 B.2.2 C.2.2 -
  Matrix.trace (A.1 * B.2.1 * C.2.2)

theorem agrees (A : Space) : tensor A A A = Tits.norm Tits.matrixCubic 1 A := by
  change _ = A.1.det + 1 * A.2.1.det + (1 : Residue)⁻¹ * A.2.2.det -
    Matrix.trace (A.1*A.2.1*A.2.2)
  simp only [tensor,rows,inv_one,one_mul,Matrix.det_fin_three]

theorem diag : ∀ u, tensor (basis u) (basis u) (basis u) = 1 := by decide +kernel

end SerreConjectureIITrialityAndExceptional.Twisted
