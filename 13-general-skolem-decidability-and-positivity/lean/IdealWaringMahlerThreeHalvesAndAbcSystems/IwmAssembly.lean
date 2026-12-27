module

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmTower
public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmWaringBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

theorem ideal_waring_of_effective_abc (h : TheoremA) (d : DicksonPillaiNiven)
    {k : ℕ} (hk : tow 5 (10^15 * 4) ≤ k) : IdealWaring k := by
  have hn : 138 ≤ k := le_trans (by decide : 138 ≤ 471600001) (remaining_interval.le.trans hk)
  apply (arithmetic_bridge d (le_trans (by decide : 6 ≤ 138) hn)).mp
  exact of_not_not (fun bad => (finite_obstruction h hn bad _ rfl).not_ge hk)

theorem ideal_waring_all_k_of_effective_abc_and_finite (h : TheoremA)
    (d : DicksonPillaiNiven) (s : SmallPowers) (w : KubinaWunderlich)
    (bridge : ∀ k : ℕ, 471600000 < k → k < tow 5 (10^15 * 4) → Good 3 2 k)
    (k : ℕ) (hk : 1 ≤ k) : IdealWaring k := by
  rcases le_or_gt k 471600000 with h1|h1
  · exact finite_waring d s w hk h1
  rcases lt_or_ge k (tow 5 (10^15 * 4)) with h2|h2
  · exact initial_waring d s hk (fun _ => bridge k h1 h2)
  · exact ideal_waring_of_effective_abc h d h2

theorem sufficient_scale {M : ℝ} (abc : EffectiveAbcMax M (1/3))
    (small : M ≤ (2:ℝ)^471600001) (d : DicksonPillaiNiven)
    (s : SmallPowers) (w : KubinaWunderlich) (k : ℕ) (hk : 1 ≤ k) : IdealWaring k := by
  rcases le_or_gt k 471600000 with h1|h1
  · exact finite_waring d s w hk h1
  apply initial_waring d s hk
  intro _
  by_contra bad
  exact (third_obstruction abc (le_trans (by decide : 138 ≤ 471600001) h1) bad).not_ge
    (small.trans (pow_le_pow_right₀ (by norm_num) h1))

end Iwm
