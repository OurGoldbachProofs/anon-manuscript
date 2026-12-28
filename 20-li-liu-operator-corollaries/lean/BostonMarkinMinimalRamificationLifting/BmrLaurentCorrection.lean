import BostonMarkinMinimalRamificationLifting.BmrGradedSolve
import BostonMarkinMinimalRamificationLifting.BmrLaurent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

open scoped commutatorElement

open MvPolynomial

variable {G I σ K : Type} [Group G] [Fintype I] [DecidableEq I] [Finite σ]
variable {p : ℕ} [Fact p.Prime] [Field K] [CharP K p]

theorem laurent_correction (x y t : G) (hc : residue x y t ∈ Subgroup.center G)
    (d : (σ → ZMod p) → (I → ZMod p) → G) (h : ∀ a, gradedAction t (d a))
    (z : (I → ZMod p) → G) (hz : ∀ a b, z (a+b) = z a * z b)
    (b : I → ZMod p) (hb : residue x y t = z b)
    (M : Matrix I I (MvPolynomial σ (ZMod p)))
    (cols : ∀ a (i : I), ⁅d a (Pi.single i 1),t⁆ =
      z (((eval a).mapMatrix M).mulVec (Pi.single i 1)))
    (v : σ → LaurentSeries K)
    (hv : ((eval₂Hom ((HahnSeries.C (Γ := ℤ)).comp (ZMod.castHom (dvd_refl p) K))
      v).mapMatrix M).det ≠ 0)
    (hd : ∀ i, M.det.degreeOf i < p) :
    ∃ a u, (d a u * y) * x * (d a u * y)⁻¹ = t := by
  obtain ⟨a,ha⟩ := matrix_descent M _ v hv (by rw [ZMod.card]; exact hd)
  exact ⟨a,graded_solve x y t hc (d a) z (h a) hz b hb _ ha (cols a)⟩

end BostonMarkinMinimalRamificationLifting

end
