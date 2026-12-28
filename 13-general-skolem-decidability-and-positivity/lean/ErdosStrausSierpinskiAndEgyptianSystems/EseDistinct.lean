module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseRepeated

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese

theorem strictPrime {p : ℕ} (hp : Nat.Prime p) (h : 3 ≤ p) (s : Sol 4 p) :
    Strict 4 p := by
  by_cases e : 2 ∣ p
  · exact evenFour h e
  by_cases r : p % 4 = 3
  · exact oddThree r
  have m : p % 4 = 1 := by omega
  obtain ⟨x,y,z,t⟩ := s
  apply t.sort
  · rintro rfl
    exact noRepeated hp m t
  · rintro rfl
    exact noRepeated hp m t.rot
  · rintro rfl
    exact noRepeated hp m t.swap

theorem strictReduction :
    (∀ n, 3 ≤ n → Strict 4 n) ↔ ∀ n, 2 ≤ n → Sol 4 n := by
  constructor
  · intro h n hn
    rcases hn.eq_or_lt with a|a
    · subst n
      exact ⟨1,2,2,by unfold Triple; decide⟩
    exact (h n a).sol
  intro h n hn
  by_cases e : 2 ∣ n
  · exact evenFour hn e
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (n:=n) (by omega)
  have u : p ≠ 2 := by rintro rfl; exact e d
  have h2 := hp.two_le
  exact (strictPrime hp (by omega) (h p h2)).lift (by omega) d

end Ese
