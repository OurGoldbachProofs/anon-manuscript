import MalleConjectureAndStackyTamagawaSystems.MstThinLimit
import MalleConjectureAndStackyTamagawaSystems.MstThinPartition
import MalleConjectureAndStackyTamagawaSystems.MstPermFiberBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {k : Type} [Field k] [NumberField k] {n : ℕ}
    {G : Subgroup (Equiv.Perm (Fin n))} {E : Type} (F : FieldCatalogue k G E)

theorem thinTransfer (Ω : Set E) {a c d : ℝ} {b e : ℕ}
    (hbase : MalleAsymptotic (fun X => FieldCount F Ω X) a b c)
    (hthin : MalleAsymptotic (fun X => FieldCount F Ωᶜ X) a e d) (h : b < e) :
    MalleAsymptotic (fun X => FieldCount F ∅ X) a e d := by
  have hm := dominantCount hbase hthin h
  simpa only [← Nat.cast_add,fieldPartition] using hm

theorem klunersTransfer (Ω : Set E) {c d : ℝ}
    (hbase : MalleAsymptotic (fun X => FieldCount F Ω X) (1/2)
      (permPowerCount (cyclicWreath 3 2) 2 (residuePowers (⊤ : Subgroup (ZMod 3)ˣ))) c)
    (hthin : MalleAsymptotic (fun X => FieldCount F Ωᶜ X) (1/2)
      (orbitNumber (MulAction.orbitRel (ZMod 3)ˣ ((ZMod 3)ˣ × (ZMod 3)ˣ))) d) :
    MalleAsymptotic (fun X => FieldCount F ∅ X) (1/2) 2 d := by
  rw [klueners_permutation_jump.1] at hbase
  rw [klunersDiagonal] at hthin
  exact thinTransfer F Ω hbase hthin (by decide)

end MalleConjectureAndStackyTamagawaSystems
