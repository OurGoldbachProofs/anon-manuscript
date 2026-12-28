import MalleConjectureAndStackyTamagawaSystems.MstWangPrimePower
import Mathlib.Data.Nat.Factorization.Induction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

theorem eighthRootOdd (m : ℕ) (hm : Nat.Coprime 2 m) : ∃ x : ZMod m, x ^ 8 = 16 := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => exact False.elim ((by decide : ¬ Nat.Coprime 2 0) hm)
  | prime_pow p n hp =>
    cases n with
    | zero =>
      rw [pow_zero]
      exact ⟨0,Subsingleton.elim _ _⟩
    | succ k =>
      let _ : Fact p.Prime := ⟨hp⟩
      exact eighthRootPrimePower (hm.of_dvd_right (dvd_pow_self p (Nat.succ_ne_zero k))) k
  | coprime a b _ _ hab ih ik =>
    obtain ⟨x,hx⟩ := ih (hm.of_dvd_right (dvd_mul_right a b))
    obtain ⟨y,hy⟩ := ik (hm.of_dvd_right (dvd_mul_left b a))
    let e := ZMod.chineseRemainder hab
    refine ⟨e.symm (x,y), e.injective ?_⟩
    rw [map_pow, e.apply_symm_apply,map_ofNat]
    exact Prod.ext hx hy

end MalleConjectureAndStackyTamagawaSystems
