import MalleConjectureAndStackyTamagawaSystems.MstUnitKernel
import MalleConjectureAndStackyTamagawaSystems.MstWangResidue

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

theorem eighthRootPrimePower {p : ℕ} [Fact p.Prime] (hp : Nat.Coprime 2 p) (k : ℕ) :
    ∃ x : ZMod (p^(k+1)), x ^ 8 = 16 := by
  have hn : p ≠ 2 := fun e => (by decide : ¬ Nat.Coprime 2 2) (e ▸ hp)
  obtain ⟨a,ha⟩ := eighthRootPrime hn
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using ((ZMod.isUnit_iff_coprime 2 p).2 hp).ne_zero
  have h16 : (16 : ZMod p) ≠ 0 := by
    rw [show (16 : ZMod p) = 2^4 by norm_num]
    exact pow_ne_zero _ h2
  have h0 : a ≠ 0 := fun e => h16 (by rw [e,zero_pow (by decide : 8 ≠ 0)] at ha; exact ha.symm)
  let h := dvd_pow_self p (Nat.succ_ne_zero k)
  let t := ZMod.unitOfCoprime 2 (hp.pow_right (k+1))
  have hc : (Nat.card (ZMod.unitsMap h).ker).Coprime 8 := by
    rw [primeReductionSize]
    exact (hp.symm.pow_left k).pow_right 3
  have he : (Units.mk0 a h0)^8 = ZMod.unitsMap h (t^4) := by
    apply Units.ext
    change a^8 = ZMod.castHom h (ZMod p) ((t : ZMod (p^(k+1)))^4)
    rw [ha,map_pow]
    simp only [t,ZMod.coe_unitOfCoprime,map_natCast]
    norm_num
  obtain ⟨z,hz⟩ := liftPower _ (ZMod.unitsMap_surjective h) 8 hc he
  refine ⟨z.val,?_⟩
  rw [← Units.val_pow_eq_pow_val,hz,Units.val_pow_eq_pow_val]
  simp only [t,ZMod.coe_unitOfCoprime]
  norm_num

end MalleConjectureAndStackyTamagawaSystems
