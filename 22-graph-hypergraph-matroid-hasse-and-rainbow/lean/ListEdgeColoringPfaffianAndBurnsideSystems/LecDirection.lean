import ListEdgeColoringPfaffianAndBurnsideSystems.LecEndOrder

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

namespace Minus
variable {m d : ℕ} (J : Anti.I m ≃ Option (Fin d))

noncomputable def direction (p : ℕ) (e : Complete.Edge d) (i : Anti.I m) :
    MvPolynomial (Anti.I m) (ZMod p) :=
  ∑ b : Bool, if ends J e b = i then Skew.eps b * MvPolynomial.X (ends J e (!b)) else 0

end Minus

end Lec
