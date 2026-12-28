module

public import SingmasterPascalAndErdosMoserSystems.SpmRadical
public import SingmasterPascalAndErdosMoserSystems.SpmBranch
public import SingmasterPascalAndErdosMoserSystems.SpmInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

theorem fixed_quadratic (abc : BinaryHeightInput) {l : ℕ} (hl : 3 ≤ l) :
    ∃ B, ∀ m n : ℕ, l ≤ m → 1 ≤ n → n.choose 2 = m.choose l → m ≤ B := by
  obtain ⟨C,hC⟩ := abc l hl (branch_simple hl)
  refine ⟨C * (l.factorial^4 * 81), fun m n hm hn h => ?_⟩
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < m) (2*l))
  calc
    m*m^(2*l) = m^(2*l+1) := by rw [pow_succ, mul_comm]
    _ ≤ m^(4*l-5) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := (hC m hm).trans (by
      rw [mul_assoc C (l.factorial^4*81)]
      exact Nat.mul_le_mul_left C (binary_comparison hn h hm))

end Spm
