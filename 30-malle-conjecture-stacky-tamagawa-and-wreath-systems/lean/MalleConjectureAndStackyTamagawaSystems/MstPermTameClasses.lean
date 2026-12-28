import MalleConjectureAndStackyTamagawaSystems.MstPermClassIndex
import MalleConjectureAndStackyTamagawaSystems.MstLocalCoefficient

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {β : Type*} [DecidableEq β] {H : Subgroup (Equiv.Perm β)}
    {n p : ℕ} [NeZero n] [Fact p.Prime]

/-- A representative of a minimal conjugacy class, placed in one block. -/
def cyclicClassRep (H : Subgroup (Equiv.Perm β)) (n : ℕ) (y : β) (u : (ZMod p)ˣ) :
    blockGroup (translationGroup (ZMod n)) H :=
  ⟨supportedPerm y (Equiv.addLeft (cyclicTorsion n p u)),
   supportedPerm_mem H y (translation_mem _)⟩

theorem cyclicClassRep_index [Fintype β] (H : Subgroup (Equiv.Perm β)) (he : n.minFac = p)
    (y : β) (u : (ZMod p)ˣ) :
    permClassIndex _ (ConjClasses.mk (cyclicClassRep H n y u)) = n - n / p :=
  (permIndex_oneBlock y _).trans (torsionLayer he u).property.2

theorem cyclicClassRep_power (hh : PermTransitive H) (hn : 1 < n) (he : n.minFac = p)
    (y z : β) (u v : (ZMod p)ˣ) (q : ℕ) :
    IsConj (cyclicClassRep H n y u ^ q) (cyclicClassRep H n z v) ↔
      (q : ZMod p) * u.val = v.val := by
  have hd : p ∣ n := he ▸ Nat.minFac_dvd n
  have hne := layer_ne_one (cyclic_base_minimum hn he) (torsionLayer he v)
  rw [← powerConjugate_iff_isConj]
  exact (supported_powerConjugate_iff hh y z hne q).trans (cyclic_label_power hd u v q)

theorem cyclicClassRep_eq (hh : PermTransitive H) (hn : 1 < n) (he : n.minFac = p)
    (y z : β) (u v : (ZMod p)ˣ) :
    ConjClasses.mk (cyclicClassRep H n y u) = ConjClasses.mk (cyclicClassRep H n z v)
      ↔ u = v := by
  rw [ConjClasses.mk_eq_mk_iff_isConj]
  have h := cyclicClassRep_power hh hn he y z u v 1
  rw [pow_one, Nat.cast_one, one_mul, Units.val_injective.eq_iff] at h
  exact h

theorem cyclicClassRep_fixed (hh : PermTransitive H) (hn : 1 < n) (he : n.minFac = p)
    (y : β) (u : (ZMod p)ˣ) (q : ℕ) :
    fixedClass q (ConjClasses.mk (cyclicClassRep H n y u)) ↔ (q : ZMod p) = 1 := by
  rw [fixedClassAt]
  have h := cyclicClassRep_power hh hn he y y u u q
  constructor
  · intro hc
    exact mul_right_cancel₀ u.ne_zero ((h.mp hc.symm).trans (one_mul _).symm)
  · intro hq
    exact (h.mpr (by rw [hq, one_mul])).symm

end MalleConjectureAndStackyTamagawaSystems
