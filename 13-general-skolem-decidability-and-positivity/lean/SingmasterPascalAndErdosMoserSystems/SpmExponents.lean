module

public import SingmasterPascalAndErdosMoserSystems.SpmEmPlus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

theorem Em.Solution.no_cube {m k : ℕ} (h : Em.Solution m k) (x : ℕ) : m ≠ x^3 := by
  intro he
  have h8 := h.mod_eight
  have h9 : m % 9 = 0 ∨ m % 9 = 1 ∨ m % 9 = 8 := by
    have a : ∀ u : Fin 9, u.val ^ 3 % 9 = 0 ∨ u.val ^ 3 % 9 = 1 ∨ u.val ^ 3 % 9 = 8 :=
      by decide
    specialize a ⟨x%9, by omega⟩
    rw [he, Nat.pow_mod]
    exact a
  rcases h9 with a|a|a
  · exact h.not_three (by omega) (by omega)
  · exact (h.minus 3 Nat.prime_three (by omega)).2.2 (by omega)
  · exact (h.plus 3 Nat.prime_three (by omega)).2.2 (by omega)

theorem Em.Solution.no_square {m k : ℕ} (h : Em.Solution m k) (x : ℕ) : m ≠ x^2 := by
  intro he
  have a : ∀ u : Fin 8, u.val ^ 2 % 8 ≠ 3 := by decide
  exact a ⟨x%8, by omega⟩ (by change (x%8)^2 % 8 = 3; rw [← Nat.pow_mod, ← he, h.mod_eight])

theorem Em.Solution.power_exponent {x d k : ℕ} (h : Em.Solution (x^d) k) :
    ¬2 ∣ d ∧ ¬3 ∣ d := by
  constructor
  · rintro ⟨j,rfl⟩
    exact h.no_square (x^j) (by rw [← pow_mul, mul_comm])
  · rintro ⟨j,rfl⟩
    exact h.no_cube (x^j) (by rw [← pow_mul, mul_comm])

theorem Em.Solution.prime_power_obstruction {p d k : ℕ} (h : Em.Solution (p^d) k)
    (hp : Nat.Prime p) (hd : 0 < d) (hm : 3 < p^d) :
    ¬ p-1 ∣ k ∧ ¬ 2 ∣ d ∧ ¬ 3 ∣ d :=
  ⟨h.avoid hm hp (dvd_pow_self p hd.ne'), h.power_exponent⟩

end Spm
