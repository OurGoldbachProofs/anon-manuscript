import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

theorem oddResidueOptions {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    IsSquare (2 : ZMod p) ∨ IsSquare (-2 : ZMod p) ∨ IsSquare (-1 : ZMod p) := by
  rw [ZMod.exists_sq_eq_two_iff hp, ZMod.exists_sq_eq_neg_two_iff hp,
    ZMod.exists_sq_eq_neg_one_iff]
  have ho := (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out : Nat.Prime p)).2 hp
  omega

theorem eighthRootPrime {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ∃ x : ZMod p, x ^ 8 = 16 := by
  rcases oddResidueOptions hp with ⟨x,h⟩|⟨x,h⟩|⟨x,h⟩
  · exact ⟨x,by rw [show x^8 = (x*x)^4 by ring, ← h]; norm_num⟩
  · exact ⟨x,by rw [show x^8 = (x*x)^4 by ring, ← h]; norm_num⟩
  · refine ⟨1+x,?_⟩
    have hs : (1+x)^2 = 2*x := by
      rw [show (1+x)^2 = 1+2*x+x*x by ring, ← h]
      ring
    rw [show (1+x)^8 = ((1+x)^2)^4 by ring, hs, mul_pow,
      show x^4 = (x*x)^2 by ring, ← h]
    norm_num

end MalleConjectureAndStackyTamagawaSystems
