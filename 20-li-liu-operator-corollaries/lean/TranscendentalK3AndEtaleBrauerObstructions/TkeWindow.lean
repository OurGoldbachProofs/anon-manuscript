import TranscendentalK3AndEtaleBrauerObstructions.TkeInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Window

open Real Finset

variable {a k X H : ℕ}


def candidates (a X H : ℕ) : Finset ℕ := primes a (X+H) \ primes a X

theorem mem_candidates (p : ℕ) :
    p ∈ candidates a X H ↔ p.Prime ∧ p % 8 = a ∧ X < p ∧ p ≤ X+H := by
  simp only [candidates, primes, mem_sdiff, mem_filter, mem_range, Nat.lt_succ_iff]
  grind

theorem lower_mass (h : Endpoints a X H) :
    (H : ℝ) - 2 * error X ≤ 4 * ∑ p ∈ candidates a X H, log (p : ℝ) := by
  have sub : primes a X ⊆ primes a (X+H) := by
    intro p
    simp only [primes, mem_filter, mem_range]
    exact fun z => ⟨by have := z.1; omega,z.2⟩
  have eq : (∑ p ∈ candidates a X H, log (p : ℝ)) + theta a X = theta a (X+H) :=
    sum_sdiff sub
  have hi := (abs_le.mp (h X (.inl rfl))).2
  have lo := (abs_le.mp (h (X+H) (.inr rfl))).1
  rw [Nat.cast_add] at lo
  linarith only [lo,hi,eq]

theorem capacity (room : Room k X H) (h : Endpoints a X H) :
    k ≤ (candidates a X H).card := by
  obtain ⟨hx,_,hd⟩ := room
  have h₁ : (2 : ℝ) ≤ X := by exact_mod_cast hx
  have pos : 0 < log ((X : ℝ)+H) := log_pos (by linarith [Nat.cast_nonneg (α := ℝ) H])
  have hu : ∑ p ∈ candidates a X H, log (p : ℝ) ≤
      (candidates a X H).card * log ((X : ℝ)+H) := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro p hp
    obtain ⟨pr,_,_,hb⟩ := (mem_candidates p).mp hp
    exact log_le_log (by exact_mod_cast pr.pos) (by exact_mod_cast hb)
  apply (Nat.cast_le (α := ℝ)).mp
  apply (mul_le_mul_iff_left₀ pos).mp
  linarith only [hd,hu,lower_mass h]

theorem select_class (room : Room k X H) (h : Endpoints a X H) :
    ∃ L : List ℕ, L.length = k ∧ L.Nodup ∧
      ∀ p ∈ L, p.Prime ∧ p % 8 = a ∧ X < p ∧ p ≤ X+H := by
  obtain ⟨S,hs,hc⟩ := exists_subset_card_eq (capacity room h)
  refine ⟨S.toList, S.length_toList.trans hc, S.nodup_toList, ?_⟩
  intro p hp
  exact (mem_candidates p).mp (hs (mem_toList.mp hp))

theorem select_five (room : Room k X H) (h : Endpoints 5 X H) :
    ∃ L : List ℕ, L.length = k ∧ L.Nodup ∧
      ∀ p ∈ L, p.Prime ∧ p % 8 = 5 ∧ X < p ∧ p ≤ X+H :=
  select_class room h

end Window
end TranscendentalK3AndEtaleBrauerObstructions
