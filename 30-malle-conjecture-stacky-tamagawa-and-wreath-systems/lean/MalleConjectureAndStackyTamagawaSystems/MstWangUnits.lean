import MalleConjectureAndStackyTamagawaSystems.MstWangCRT

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

theorem twoFourthPower {m : ℕ} (hm : Nat.Coprime 2 m) :
    ∃ u : (ZMod m)ˣ, u^8 = (ZMod.unitOfCoprime 2 hm)^4 := by
  obtain ⟨x,hx⟩ := eighthRootOdd m hm
  have e : x^8 = ((ZMod.unitOfCoprime 2 hm : ZMod m))^4 := by
    rw [hx,ZMod.coe_unitOfCoprime]
    norm_num
  have hu : IsUnit (x^8) := e.symm ▸ ((ZMod.unitOfCoprime 2 hm).isUnit.pow 4)
  obtain ⟨u,rfl⟩ := (isUnit_pow_iff (by decide : 8 ≠ 0)).mp hu
  exact ⟨u,Units.ext e⟩

theorem twoDyadicPower {m : ℕ} (hm : Nat.Coprime 2 m) (r : ℕ) :
    ∃ u : (ZMod m)ˣ, u^(8 * 2^r) = (ZMod.unitOfCoprime 2 hm)^(4 * 2^r) := by
  obtain ⟨u,h⟩ := twoFourthPower hm
  exact ⟨u, by rw [pow_mul,h,pow_mul]⟩

end MalleConjectureAndStackyTamagawaSystems
