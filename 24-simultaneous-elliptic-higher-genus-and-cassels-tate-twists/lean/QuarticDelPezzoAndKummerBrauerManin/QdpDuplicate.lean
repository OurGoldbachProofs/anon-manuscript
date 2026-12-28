module
public import QuarticDelPezzoAndKummerBrauerManin.QdpDiagonal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

variable {R I : Type} [CommRing R] [CharP R 2] [Fintype I]

theorem duplicate_zero (v : I → R) :
    ∑ p : I × Bool, v p.1 = 0 := by
  rw [Fintype.sum_prod_type]
  simp [CharTwo.two_eq_zero]

theorem copy_shift (u z : I → R) :
    ∑ i, ((u i + z i)^2 + u i^2) = ∑ i, z i^2 := by
  apply Finset.sum_congr rfl
  intro i _
  rw [CharTwo.add_sq,add_right_comm,CharTwo.add_self_eq_zero,zero_add]

theorem mixed_square (r : I → R) (z : I → R) :
    (∑ i, r i * z i)^2 = ∑ i, (r i)^2*(z i)^2 := by
  simp only [CharTwo.sum_sq,mul_pow]

theorem binary_points (z : I → Bit) :
    ∑ i, (z i)^2 = ∑ i, z i :=
  Finset.sum_congr rfl fun i _ => (show ∀ x : Bit, x^2 = x by decide) _

end Qdp
