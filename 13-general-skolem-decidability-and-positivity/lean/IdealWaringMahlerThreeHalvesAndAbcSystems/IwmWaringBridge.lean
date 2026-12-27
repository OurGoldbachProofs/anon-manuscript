module

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmSmall
public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmRange
public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

theorem arithmetic_bridge (h : DicksonPillaiNiven) {k : ℕ} (hk : 6 ≤ k) :
    Good 3 2 k ↔ IdealWaring k := h k hk

theorem initial_waring (d : DicksonPillaiNiven) (s : SmallPowers) {k : ℕ}
    (hk : 1 ≤ k) (h : 6 ≤ k → Good 3 2 k) : IdealWaring k := by
  by_cases h6 : 6 ≤ k
  · exact (arithmetic_bridge d h6).mp (h h6)
  by_cases h3 : 3 ≤ k
  · exact (ideal_iff_cover hk).mpr (s k h3 (by omega))
  interval_cases k
  · exact first_power
  · exact second_power

theorem finite_waring (d : DicksonPillaiNiven) (s : SmallPowers) (w : KubinaWunderlich)
    {k : ℕ} (hk : 1 ≤ k) (hb : k ≤ 471600000) : IdealWaring k :=
  initial_waring d s hk (fun h => w k h hb)

end Iwm
