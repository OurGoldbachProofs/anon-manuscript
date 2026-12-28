module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseWheelFive
public import ErdosStrausSierpinskiAndEgyptianSystems.EseDensityFive
public import ErdosStrausSierpinskiAndEgyptianSystems.EseSize

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese

theorem fivePrime :
    (∀ n, 2 ≤ n → Sol 5 n) ↔ ∀ p, Nat.Prime p → p % 1260 = 1 → Sol 5 p := by
  rw [primeReduction]
  exact ⟨fun h p hp _ => h p hp, fun h p hp =>
    (reduceFive hp.pos).elim id (fun a => h p hp (by simpa [leftFive] using a))⟩

theorem fiveLift (n : ℕ) : n % 1260 = 1 ↔ n % 2520 = 1 ∨ n % 2520 = 1261 := by
  rw [← Nat.mod_mod_of_dvd n (show 1260 ∣ 2520 by decide)]
  have l := Nat.mod_lt n (by decide : 0 < 2520)
  omega

theorem nonsquareLift : ¬∃ x : ℕ, x^2 % 2520 = 1261 := by
  rintro ⟨x,h⟩
  have e : x^2 % 8 = 5 := by
    rw [← Nat.mod_mod_of_dvd (x^2) (show 8 ∣ 2520 by decide),h]
  rw [pow_two,Nat.mul_mod] at e
  have a : ∀ r : Fin 8, r.val*r.val % 8 ≠ 5 := by decide
  exact a ⟨x%8,Nat.mod_lt _ (by decide)⟩ e

theorem fiveFiltered :
    (∀ n, 2 ≤ n → Sol 5 n) ↔
    ∀ p, Nat.Prime p → p % 1260 = 1 → pass5_12 p → Sol 5 p := by
  rw [fivePrime]
  refine ⟨fun h p hp a _ => h p hp a,?_⟩
  intro h p hp a
  have b : p % 60 = 1 := by
    rw [← Nat.mod_mod_of_dvd p (show 60 ∣ 1260 by decide),a]
  by_contra t
  exact t (h p hp a (counted5_12.2.1 p hp.pos b t))

end Ese
