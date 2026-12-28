import MalleConjectureAndStackyTamagawaSystems.MstPermOrbitReduction
import MalleConjectureAndStackyTamagawaSystems.MstPermLabeledTranslations
import MalleConjectureAndStackyTamagawaSystems.MstPrimeOrbits

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {n p : ℕ} [NeZero n] [Fact p.Prime]

/-- The permitted residues at the least prime divisor. -/
def residuePowers (U : Subgroup (ZMod p)ˣ) (k : ℕ) : Prop :=
  ∃ u ∈ U, u.val = (k : ZMod p)

theorem residuePowers_one (U : Subgroup (ZMod p)ˣ) : residuePowers U 1 :=
  ⟨1, U.one_mem, by simp⟩

def torsionLayer (he : n.minFac = p) (u : (ZMod p)ˣ) :
    indexLayer (translationGroup (ZMod n)) (n - n / p) :=
  ⟨Equiv.addLeft (cyclicTorsion n p u), translation_mem _,
    (cyclic_label_order he).mpr (cyclicTorsion_unit_order (he ▸ Nat.minFac_dvd n) u)⟩

theorem torsionLayer_bijective (he : n.minFac = p) :
    Function.Bijective (torsionLayer he) := by
  have hd : p ∣ n := he ▸ Nat.minFac_dvd n
  constructor
  · intro a b e
    apply Units.ext
    apply cyclicTorsion_injective hd
    apply translation_injective
    exact congrArg Subtype.val e
  · rintro ⟨_, ⟨a, rfl⟩, ha⟩
    obtain ⟨u, rfl⟩ := cyclicTorsion_units hd ((cyclic_label_order he).mp ha)
    exact ⟨u, rfl⟩

theorem torsionLayer_step (he : n.minFac = p) (U : Subgroup (ZMod p)ˣ)
    (u v : (ZMod p)ˣ) :
    permPowerStep (translationGroup (ZMod n)) (n - n / p) (residuePowers U)
      (torsionLayer he u) (torsionLayer he v) ↔ powerRelation U u v := by
  have hd : p ∣ n := he ▸ Nat.minFac_dvd n
  rw [inPowerOrbit]
  constructor
  · rintro ⟨k, ⟨s, hs, hk⟩, hp⟩
    refine ⟨s, hs, Units.ext ?_⟩
    change s.val * v.val = u.val
    rw [hk]
    exact (cyclic_label_power hd v u k).mp hp
  · rintro ⟨s, hs, hs'⟩
    refine ⟨s.val.val, ⟨s, hs, (ZMod.natCast_zmod_val s.val).symm⟩,
      (cyclic_label_power hd v u _).mpr ?_⟩
    rw [ZMod.natCast_zmod_val]
    exact congrArg Units.val hs'

end MalleConjectureAndStackyTamagawaSystems
