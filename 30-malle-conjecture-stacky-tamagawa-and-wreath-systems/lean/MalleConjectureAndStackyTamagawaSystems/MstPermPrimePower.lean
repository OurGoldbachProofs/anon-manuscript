import MalleConjectureAndStackyTamagawaSystems.MstPermCyclicWreath
import MalleConjectureAndStackyTamagawaSystems.MstPermNoncentral
import Mathlib.GroupTheory.PGroup

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {p : ℕ} [Fact p.Prime]

theorem cyclicWreath_pgroup (r s : ℕ) : IsPGroup p (cyclicWreath (p ^ r) (p ^ s)) := by
  apply IsPGroup.of_card (n := r * p ^ s + s)
  rw [cyclicWreath_card, pow_add, pow_mul]

theorem cyclicWreath_noncentral {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 1 < n) (hm : 1 < m)
    (u : cyclicWreath n m) (he : permIndex u.val = n - n / n.minFac) :
    u ∉ Subgroup.center (cyclicWreath n m) := by
  have : Fact (1 < m) := ⟨hm⟩
  exact (cyclic_translation_minimum hn).not_mem_center (translation_transitive _) u he

theorem cyclicWreath_prime_noncentral (s : ℕ)
    (u : cyclicWreath p (p ^ (s + 1))) (he : permIndex u.val = p - 1) :
    u ∉ Subgroup.center (cyclicWreath p (p ^ (s + 1))) := by
  have hp := Fact.out (p := p.Prime)
  have : Fact (1 < p ^ (s + 1)) := ⟨one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero _)⟩
  exact (prime_translation_minimum hp).not_mem_center (translation_transitive _) u he

theorem cyclicWreath_prime_card (s : ℕ) :
    Nat.card (cyclicWreath p (p ^ (s + 1))) = p ^ (p ^ (s + 1) + (s + 1)) := by
  rw [cyclicWreath_card, pow_add p (p ^ (s + 1)) (s + 1)]

end MalleConjectureAndStackyTamagawaSystems
