import MalleConjectureAndStackyTamagawaSystems.MstWangUnits
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {A : Type*} [Group A] {m : ℕ}

theorem wangCharacter (hm : Nat.Coprime 2 m) (χ : (ZMod m)ˣ →* A)
    (r : ℕ) (hexp : ∀ x : A, x ^ (8 * 2^r) = 1) :
    χ (ZMod.unitOfCoprime 2 hm) ^ (4 * 2^r) = 1 := by
  obtain ⟨u,e⟩ := twoDyadicPower hm r
  rw [← map_pow, ← e, map_pow,hexp]

theorem wangExclusion (hm : Nat.Coprime 2 m) (χ : (ZMod m)ˣ →* A)
    (r : ℕ) (hexp : ∀ x : A, x ^ (8 * 2^r) = 1) :
    orderOf (χ (ZMod.unitOfCoprime 2 hm)) ≠ 8 * 2^r := by
  intro he
  have hd := orderOf_dvd_of_pow_eq_one (wangCharacter hm χ r hexp)
  rw [he] at hd
  have hn := Nat.le_of_dvd (by positivity : 0 < 4 * 2^r) hd
  have hp : 0 < 2^r := by positivity
  omega

end MalleConjectureAndStackyTamagawaSystems
