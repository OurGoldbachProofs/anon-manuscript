import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Window


open Real Finset

/-- The two endpoint errors and the desired prime mass must fit in the window. -/
def Room (k d M X H : ℕ) : Prop :=
  2 ≤ X ∧ H ≤ X ∧ 2 * d * error M X + d * k * Real.log ((X : ℝ)+H) ≤ H

def candidates (P : ℕ → Prop) (X H : ℕ) : Finset ℕ := primes P (X+H) \ primes P X

variable {P : ℕ → Prop} {m k d M X H : ℕ}

theorem mem_candidates (p : ℕ) :
    p ∈ candidates P X H ↔ X < p ∧ p ≤ X+H ∧ p.Prime ∧ P p := by
  classical
  simp only [candidates, primes, mem_sdiff, mem_filter, mem_range, Nat.lt_succ_iff]
  grind

theorem lower_mass (h : Endpoints P d M X H) :
    (H : ℝ) - 2 * d * error M X ≤ d * ∑ p ∈ candidates P X H, log (p : ℝ) := by
  classical
  have sub : primes P X ⊆ primes P (X+H) := by
    intro p
    simp only [primes, mem_filter, mem_range]
    exact fun z => ⟨by have := z.1; omega,z.2⟩
  have eq : (∑ p ∈ candidates P X H, log (p : ℝ)) + theta P X = theta P (X+H) :=
    sum_sdiff sub
  have hi := (abs_le.mp (h X (.inl rfl))).2
  have lo := (abs_le.mp (h (X+H) (.inr rfl))).1
  rw [← eq,Nat.cast_add] at lo
  linarith only [lo,hi]

theorem capacity (hd : 0 < d) (room : Room k d M X H) (h : Endpoints P d M X H) :
    k ≤ (candidates P X H).card := by
  obtain ⟨hx,_,hr⟩ := room
  have h₁ : (2 : ℝ) ≤ X := by exact_mod_cast hx
  have pos : 0 < log ((X : ℝ)+H) := log_pos (by linarith [Nat.cast_nonneg (α := ℝ) H])
  have hu : ∑ p ∈ candidates P X H, log (p : ℝ) ≤
      (candidates P X H).card * log ((X : ℝ)+H) := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro p hp
    obtain ⟨_,hb,pr,_⟩ := (mem_candidates p).mp hp
    exact log_le_log (by exact_mod_cast pr.pos) (by exact_mod_cast hb)
  apply (Nat.cast_le (α := ℝ)).mp
  apply (mul_le_mul_iff_left₀ pos).mp
  apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < d by exact_mod_cast hd)).mp
  linarith only [hr, mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) d), lower_mass h]

theorem select_cubic (room : Room k 18 6 X H) (h : CubicERH X H) :
    ∃ L : List ℕ, L.Nodup ∧ L.length = k ∧ ∀ q ∈ L,
      X < q ∧ q ≤ X+H ∧ q.Prime ∧ q % 9 = 4 ∧ ∃ t : ℕ, t^3 % q = 2 := by
  obtain ⟨S,hs,hc⟩ := exists_subset_card_eq (capacity (by decide) room h)
  refine ⟨S.toList, S.nodup_toList, S.length_toList.trans hc, ?_⟩
  intro p hp
  exact (mem_candidates p).mp (hs (mem_toList.mp hp))

theorem select_progression (hm : 2 ≤ m) (room : Room k (Nat.totient m) (2*m) X H)
    (h : ProgressionERH m X H) :
    ∃ q : Fin k ↪ ℕ, ∀ i, X < q i ∧ q i ≤ X+H ∧ (q i).Prime ∧ q i % m = 1 := by
  obtain ⟨S,hs,hc⟩ := exists_subset_card_eq (capacity (Nat.totient_pos.mpr (by omega)) room h)
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hc)).symm
  refine ⟨⟨fun i => (e i).val, Subtype.val_injective.comp e.injective⟩, fun i => ?_⟩
  exact (mem_candidates _).mp (hs (e i).property)

end Window
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
