import MalleConjectureAndStackyTamagawaSystems.MstPermTranslations
import MalleConjectureAndStackyTamagawaSystems.MstPermMinimum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {n : ℕ} [NeZero n]

theorem cyclic_translation_index (a : ZMod n) :
    permIndex (Equiv.addLeft a) = n - n / addOrderOf a := by
  rw [permIndex_translation_nat, ZMod.card]

theorem cyclic_translation_order (n : ℕ) [NeZero n] :
    addOrderOf ((n / n.minFac : ℕ) : ZMod n) = n.minFac := by
  have hd : n / n.minFac ∣ n := Nat.div_dvd_of_dvd (Nat.minFac_dvd n)
  rw [ZMod.addOrderOf_coe _ (NeZero.ne n), Nat.gcd_eq_right hd,
    Nat.div_div_self (Nat.minFac_dvd n) (NeZero.ne n)]

theorem cyclic_translation_minimum (hn : 1 < n) :
    IsPermMinimum (translationGroup (ZMod n)) (n - n / n.minFac) := by
  have hp := Nat.minFac_prime (ne_of_gt hn)
  let a : ZMod n := ((n / n.minFac : ℕ) : ZMod n)
  have ha : addOrderOf a = n.minFac := cyclic_translation_order n
  constructor
  · refine ⟨Equiv.addLeft a, translation_mem _, ?_, ?_⟩
    · rw [← permIndex_pos_iff, cyclic_translation_index, ha]
      exact Nat.sub_pos_of_lt (Nat.div_lt_self (NeZero.pos n) hp.one_lt)
    · rw [cyclic_translation_index, ha]
  · rintro _ ⟨b, rfl⟩ hne
    rw [cyclic_translation_index]
    have hb : b ≠ 0 := fun h => hne ((translation_eq_one_iff b).mpr h)
    have hd := translation_minFac_bound hb
    rw [ZMod.card] at hd
    exact Nat.sub_le_sub_left (Nat.div_le_div_left hd hp.pos) _

theorem cyclic_translation_extremal (a : ZMod n) :
    permIndex (Equiv.addLeft a) = n - n / n.minFac ↔ addOrderOf a = n.minFac := by
  rw [cyclic_translation_index]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have he : n / addOrderOf a = n / n.minFac := by
    have := Nat.div_le_self n (addOrderOf a)
    have := Nat.div_le_self n n.minFac
    omega
  have hd := addOrderOf_dvd_natCard a
  rw [Nat.card_zmod] at hd
  exact (Nat.div_div_self hd (NeZero.ne n)).symm.trans
    ((congrArg (n / ·) he).trans (Nat.div_div_self (Nat.minFac_dvd n) (NeZero.ne n)))

theorem prime_translation_minimum (hp : n.Prime) :
    IsPermMinimum (translationGroup (ZMod n)) (n - 1) := by
  have h := cyclic_translation_minimum hp.one_lt
  rw [hp.minFac_eq, Nat.div_self hp.pos] at h
  exact h

end MalleConjectureAndStackyTamagawaSystems
