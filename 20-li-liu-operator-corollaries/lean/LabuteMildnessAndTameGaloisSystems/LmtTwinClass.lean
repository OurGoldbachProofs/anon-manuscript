import LabuteMildnessAndTameGaloisSystems.LmtTwinMaps
import LabuteMildnessAndTameGaloisSystems.LmtTwinOrder
import LabuteMildnessAndTameGaloisSystems.LmtDilationDepth
import LabuteMildnessAndTameGaloisSystems.LmtSharpClass
import LabuteMildnessAndTameGaloisSystems.LmtCentralProjections

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

theorem abelian_projection {G A : Type} [Group G] [CommGroup A] (f : G →* A) {n : ℕ}
    (hn : 1 ≤ n) {g : G} (hg : g ∈ (⊤ : Subgroup G).lowerCentralSeries n) : f g = 1 :=
  project_central f hn (abelian_depth A) hg

theorem twin_kill (p c m d : ℕ) (hc : 3 ≤ c) :
    (⊤ : Subgroup (twin p c m d)).lowerCentralSeries c = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  apply Subgroup.mem_bot.mpr
  apply twin_ext
  · exact project_central toShort hc (rotor_nil p 3) hg
  · exact project_central toLong le_rfl (rotor_nil p c) hg
  · exact abelian_projection (toMarks (p := p) (c := c) (m := m) (d := d)) (by omega : 1 ≤ c) hg

theorem twin_class (p c m d : ℕ) [Fact p.Prime] (hc : 3 ≤ c) :
    Group.nilpotencyClass (twin p c m d) = c := by
  have := (twin_primary p c m d).isNilpotent
  apply le_antisymm
  · exact Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp (twin_kill p c m d hc)
  · exact lower_via_rotor (p := p) (c := c) (toLong (m := m) (d := d)) (inertia p c m none) (inertia p c m (some none)) rfl rfl

end LabuteMildnessAndTameGaloisSystems

end
