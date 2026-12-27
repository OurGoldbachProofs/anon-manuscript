import ListEdgeColoringPfaffianAndBurnsideSystems.LecWideBase
import ListEdgeColoringPfaffianAndBurnsideSystems.LecExpansion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

namespace Wide
variable {m d : ℕ} (J : Anti.I m ≃ Option (Fin d))

noncomputable def direction (r p : ℕ) (e : Complete.Edge d) (i : Anti.I m) :
    MvPolynomial (Anti.I m) (R m r p) :=
  ∑ b : Bool, if Minus.ends J e b = i then
    Skew.eps b * MvPolynomial.X (Minus.ends J e (!b)) else 0

theorem direction_map (r p : ℕ) (e : Complete.Edge d) (i : Anti.I m) :
    MvPolynomial.map MvPolynomial.C (Minus.direction J p e i) = direction J r p e i := by
  rw [Minus.direction, direction, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  cases b <;> split <;> simp [Skew.eps]
  ring

theorem coef_map (r p : ℕ) (a : Anti.I m ≃ Fin (2*m)) (σ : Equiv.Perm (Anti.I m)) :
    MvPolynomial.map MvPolynomial.C (Anti.coef p a σ) = coef r p a σ := by
  simp [coef, Anti.coef]

theorem expansion (hd : d + 1 = 2 * m) (r p : ℕ) :
    (∏ e, ∑ i, MvPolynomial.C (direction J r p e i) * MvPolynomial.X i) =
      ∑ σ, MvPolynomial.C (coef r p (Minus.idx J hd) σ) *
        ∏ i, MvPolynomial.X i ^ Anti.power (Minus.idx J hd) σ i := by
  let φ : MvPolynomial (Anti.I m) (ZMod p) →+* MvPolynomial (Anti.I m) (R m r p) :=
    MvPolynomial.map MvPolynomial.C
  have h := congrArg (MvPolynomial.map φ) (Minus.expansion J hd p)
  simpa only [map_sum, map_prod, map_pow, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
    φ, direction_map J r p, coef_map r p] using h

end Wide

end Lec
