import BostonMarkinMinimalRamificationLifting.BmrJacobian
import BostonMarkinMinimalRamificationLifting.BmrLinearSolve

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

open scoped commutatorElement

variable {G I : Type} [Group G] [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

theorem graded_solve (x y t : G) (hc : residue x y t ∈ Subgroup.center G)
    (d z : (I → ZMod p) → G) (h : gradedAction t d) (hz : ∀ a b, z (a+b) = z a * z b)
    (b : I → ZMod p) (hb : residue x y t = z b)
    (A : Matrix I I (ZMod p)) (hn : A.det ≠ 0)
    (cols : ∀ i : I, ⁅d (Pi.single i 1),t⁆ = z (A.mulVec (Pi.single i 1))) :
    ∃ u, (d u * y) * x * (d u * y)⁻¹ = t := by
  obtain ⟨u,hu,_⟩ := solve_residual A hn b
  have he : z 0 = 1 := by
    have hh := hz 0 0
    rw [add_zero] at hh
    exact mul_left_cancel (hh.symm.trans (mul_one _).symm)
  refine ⟨u, (residue_one _ _ _).mp ?_⟩
  rw [correction x y t _ hc,hb,from_columns h A z hz cols u,←hz,hu,he]

theorem graded_criterion (x y t : G) (hc : residue x y t ∈ Subgroup.center G)
    (d z : (I → ZMod p) → G) (h : gradedAction t d) (hz : ∀ a b, z (a+b) = z a * z b)
    (inj : Function.Injective z) (b : I → ZMod p) (hb : residue x y t = z b)
    (A : Matrix I I (ZMod p))
    (cols : ∀ i : I, ⁅d (Pi.single i 1),t⁆ = z (A.mulVec (Pi.single i 1))) (u : I → ZMod p) :
    (d u * y) * x * (d u * y)⁻¹ = t ↔ A.mulVec u = -b := by
  have he : z 0 = 1 := by
    have hh := hz 0 0
    rw [add_zero] at hh
    exact mul_left_cancel (hh.symm.trans (mul_one _).symm)
  rw [←residue_one,correction x y t _ hc,hb,from_columns h A z hz cols u,←hz,←he,
    inj.eq_iff,add_eq_zero_iff_eq_neg']

end BostonMarkinMinimalRamificationLifting

end
