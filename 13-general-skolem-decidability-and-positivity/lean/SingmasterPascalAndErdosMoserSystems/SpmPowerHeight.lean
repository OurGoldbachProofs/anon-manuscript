module

public import SingmasterPascalAndErdosMoserSystems.SpmRadical
public import SingmasterPascalAndErdosMoserSystems.SpmInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

theorem triangle_high_power (abc : EffectiveAbcMax) {n u d : ℕ} (hn : 1 ≤ n)
    (hu : 0 < u) (hd : 3 ≤ d) (he : n.choose 2 = u^d) :
    (2*n-1)^2 ≤ towerTwo 6 (10^15*7) := by
  have hv : 0 < 2*n-1 := by omega
  have h := triangle_square hn he
  rw [add_comm] at h
  exact (abc 1 _ _ (by decide) (by positivity) (by simp) h).resolve_right
    (fun a => (high_power_gap hu hv hd h).not_ge
      (a.trans (Nat.pow_le_pow_left (power_rad hu hv (by omega : 0 < d)) 7)))

end Spm
