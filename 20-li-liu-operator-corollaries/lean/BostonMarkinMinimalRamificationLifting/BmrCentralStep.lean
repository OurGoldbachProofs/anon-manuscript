import BostonMarkinMinimalRamificationLifting.BmrGradedSolve
import BostonMarkinMinimalRamificationLifting.BmrStableRows

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

open scoped commutatorElement

variable {G H I : Type} [Group G] [Group H] [Fintype I] [DecidableEq I]
variable {p : ℕ} [Fact p.Prime]

theorem step_central (π : G →* H) (central : π.ker ≤ Subgroup.center G)
    (x y t : G) (prev : π y * π x * (π y)⁻¹ = π t)
    (d z : (I → ZMod p) → G) (h : gradedAction t d) (hz : ∀ a b, z (a+b) = z a * z b)
    (cover : ∀ a ∈ π.ker, ∃ b, a = z b) (A : Matrix I I (ZMod p)) (hn : A.det ≠ 0)
    (cols : ∀ i : I, ⁅d (Pi.single i 1),t⁆ = z (A.mulVec (Pi.single i 1))) :
    ∃ u, (d u * y) * x * (d u * y)⁻¹ = t ∧ Commute (π (d u)) (π t) := by
  have hk : residue x y t ∈ π.ker := by
    rw [MonoidHom.mem_ker,residue,map_mul,map_mul,map_mul,map_inv,map_inv,prev,mul_inv_cancel]
  obtain ⟨b,hb⟩ := cover _ hk
  obtain ⟨u,hu⟩ := graded_solve x y t (central hk) d z h hz b hb A hn cols
  refine ⟨u,hu,(old_row_stable_iff π x y t (d u) prev).mp ?_⟩
  simpa only [map_mul,map_inv] using congrArg π hu

end BostonMarkinMinimalRamificationLifting

end
