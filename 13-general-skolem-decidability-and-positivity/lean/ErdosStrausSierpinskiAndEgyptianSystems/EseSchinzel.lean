module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseScaling

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese

/-- For large thresholds one needs a finite initial interval as well as primes. -/
theorem finiteBridge {k N : ℕ} (hN : 2 ≤ N) :
    (∀ n, N ≤ n → Sol k n) ↔
    (∀ p, Nat.Prime p → N ≤ p → Sol k p) ∧ (∀ n, N ≤ n → n < N*N → Sol k n) := by
  refine ⟨fun h => ⟨fun p _ => h p,fun n e _ => h n e⟩, ?_⟩
  rintro ⟨P,B⟩ n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases pr : Nat.Prime n
    · exact P n pr hn
    by_cases sm : n < N*N
    · exact B n hn sm
    obtain ⟨a,b,ha,hb,f⟩ := (Nat.not_prime_iff_exists_mul_eq (hN.trans hn)).mp pr
    by_cases la : N ≤ a
    · exact (ih a ha la).lift (by omega) ⟨b,f.symm⟩
    have lb : N ≤ b := by
      by_contra! h
      have := Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_of_not_ge la) h
      omega
    exact (ih b hb lb).lift (by omega) ⟨a,by rw [mul_comm]; exact f.symm⟩

def Eventual (k : ℕ) : Prop := ∃ N, ∀ n, N ≤ n → Sol k n

theorem eventualCriterion (k : ℕ) : Eventual k ↔
    ∃ N, 2 ≤ N ∧ (∀ p, Nat.Prime p → N ≤ p → Sol k p) ∧
      (∀ n, N ≤ n → n < N*N → Sol k n) := by
  constructor
  · rintro ⟨N,h⟩
    exact ⟨N+2, by omega, (finiteBridge (by omega)).mp (fun n hn => h n (by omega))⟩
  rintro ⟨N,hN,h⟩
  exact ⟨N,(finiteBridge hN).mpr h⟩

end Ese
