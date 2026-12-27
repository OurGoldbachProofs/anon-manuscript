import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbInterfaces
import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbAdelicSum
import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbLocalNorm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace PrimeWindow

open Finset
open Family

def Room (k X H : ℕ) : Prop :=
  2 ≤ X ∧ H ≤ X ∧ 2 * error X + k * Real.log ((X : ℝ)+H) ≤ H

def candidates (X H : ℕ) : Finset ℕ := primes (X+H) \ primes X

variable {k X H : ℕ}

theorem mem_candidates (p : ℕ) :
    p ∈ candidates X H ↔ X < p ∧ p ≤ X+H ∧ p.Prime := by
  simp only [candidates, primes, mem_sdiff, mem_filter, mem_range, Nat.lt_succ_iff]
  grind

theorem lower_mass (h : Endpoints X H) :
    (H : ℝ) - 2 * error X ≤ ∑ p ∈ candidates X H, Real.log (p : ℝ) := by
  have sub : primes X ⊆ primes (X+H) := by
    intro p
    simp only [primes, mem_filter, mem_range]
    exact fun z => ⟨by have := z.1; omega,z.2⟩
  have eq : (∑ p ∈ candidates X H, Real.log (p : ℝ)) + theta X = theta (X+H) :=
    sum_sdiff sub
  have hi := (abs_le.mp (h X (.inl rfl))).2
  have lo := (abs_le.mp (h (X+H) (.inr rfl))).1
  rw [← eq,Nat.cast_add] at lo
  linarith only [lo,hi]

theorem capacity (room : Room k X H) (h : Endpoints X H) :
    k ≤ (candidates X H).card := by
  obtain ⟨hx,_,hr⟩ := room
  have h₁ : (2 : ℝ) ≤ X := by exact_mod_cast hx
  have pos : 0 < Real.log ((X : ℝ)+H) := Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) H])
  have hu : ∑ p ∈ candidates X H, Real.log (p : ℝ) ≤
      (candidates X H).card * Real.log ((X : ℝ)+H) := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro p hp
    obtain ⟨_,hb,pr⟩ := (mem_candidates p).mp hp
    exact Real.log_le_log (by exact_mod_cast pr.pos) (by exact_mod_cast hb)
  apply (Nat.cast_le (α := ℝ)).mp
  apply (mul_le_mul_iff_left₀ pos).mp
  linarith only [hr,hu,lower_mass h]

def Valid (L : List ℕ) (k X H : ℕ) : Prop :=
  L.Nodup ∧ L.length = k ∧ ∀ q ∈ L, X < q ∧ q ≤ X+H ∧ q.Prime

theorem select_list (room : Room k X H) (h : Endpoints X H) :
    ∃ L, Valid L k X H := by
  obtain ⟨S,hs,hc⟩ := exists_subset_card_eq (capacity room h)
  exact ⟨S.toList,S.nodup_toList,S.length_toList.trans hc,
    fun p hp => (mem_candidates p).mp (hs (mem_toList.mp hp))⟩

def Result {ℓ : ℕ} [Fact ℓ.Prime] (D : Data ℓ) (L : List ℕ) (k : ℕ) : Prop :=
  (Soluble D L ℚ ↔ ℓ ∣ k) ∧ Soluble D L ℝ ∧ (∀ p : ℕ, ∀ [Fact p.Prime], Soluble D L ℚ_[p]) ∧
    Nonempty (Adeles D L) ∧ (∀ P, pairing D L P = ↑(k / ℓ : ℚ)) ∧
    (¬ℓ ∣ k → index (size D L) = ℓ ∧ ∀ j, ¬∃ x, orderNorm D x = (mark D j : ℤ_[D.r])^k)

theorem realize {ℓ : ℕ} [Fact ℓ.Prime] (D : Data ℓ) (L : List ℕ) (e : L.length = k) :
    Result D L k := by
  subst k
  exact ⟨exact_divisibility D L,real_point D L,padic_point D L,adeles_exist D L,
    pairing_value D L,fun h => ⟨(exact_index D L h).1,fun j => mt (exact_norm D j _).mp h⟩⟩

theorem short_window (ℓ : ℕ) [Fact ℓ.Prime] (room : Room k X H) (h : Endpoints X H) :
    ∃ (D : Data ℓ) (L : List ℕ), Valid L k X H ∧ Result D L k := by
  obtain ⟨D⟩ := parameters_exist ℓ
  obtain ⟨L,hL⟩ := select_list room h
  exact ⟨D,L,hL,realize D L hL.2.1⟩

end PrimeWindow
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
