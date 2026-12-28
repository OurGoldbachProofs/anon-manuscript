module

public import SingmasterPascalAndErdosMoserSystems.SpmEmReciprocal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm.Em

/-- Denominator left after removing some prime factors from the reciprocal sum. -/
def residual (s : Finset ℕ) (n c d : ℕ) : Prop :=
  ∃ z : ℤ, (d : ℚ) * (weight s + (c : ℚ) / n) = z

theorem residual.erase {s : Finset ℕ} {n c d p : ℕ} (h : residual s n c d)
    (hp : p ∈ s) (hpos : 0 < p) : residual (s.erase p) n c (d * p) := by
  obtain ⟨z, hz⟩ := h
  refine ⟨p * z - d, ?_⟩
  have ht : weight s = 1 / (p : ℚ) + weight (s.erase p) :=
    (Finset.add_sum_erase _ _ hp).symm
  push_cast
  rw [← hz, ht]
  have hpq : 0 < (p : ℚ) := by positivity
  field_simp
  ring

theorem residual.min_bound {s : Finset ℕ} {n c d p : ℕ} (h : residual s n c d)
    (hd : 0 < d) (hc : 0 < c) (hpos : 0 < p) (hpn : p ≤ n) (hmin : ∀ q ∈ s, p ≤ q) :
    p ≤ d * (s.card + c) := by
  obtain ⟨z, hz⟩ := h
  have hn := hpos.trans_le hpn
  have hw : 0 ≤ weight s := Finset.sum_nonneg fun i _ => by positivity
  have hz' : (0 : ℚ) < z := by rw [← hz]; positivity
  have hz1 : (1 : ℤ) ≤ z := by
    have hz0 : (0 : ℤ) < z := by exact_mod_cast hz'
    omega
  have h1 : (1 : ℚ) ≤ d * (weight s + (c : ℚ) / n) := by rw [hz]; exact_mod_cast hz1
  have hs : weight s ≤ (s.card : ℚ) / p := by
    calc
      _ ≤ ∑ _q ∈ s, 1 / (p : ℚ) :=
        Finset.sum_le_sum fun q hq => one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast hmin q hq)
      _ = _ := by simp [div_eq_mul_inv]
  have hq : (c : ℚ) / n ≤ (c : ℚ) / p := by gcongr
  have hu := h1.trans (mul_le_mul_of_nonneg_left (add_le_add hs hq) (Nat.cast_nonneg d))
  rw [← add_div, ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul] at hu
  exact_mod_cast hu

theorem residual.bound {s : Finset ℕ} {n c d B : ℕ} (h : residual s n c d)
    (hc : 0 < c) (hd : 0 < d) (hb : s.card + c ≤ B) (hs : ∀ p ∈ s, 0 < p ∧ p ≤ n) :
    d * B * (∏ p ∈ s, p) ≤ (d * B) ^ (2 ^ s.card) := by
  induction s using Finset.strongInductionOn generalizing d with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h0 | hne
    · subst s; simp
    let p := s.min' hne
    have hp : p ∈ s := s.min'_mem hne
    obtain ⟨hp0, hpn⟩ := hs p hp
    have hcut := (h.min_bound hd hc hp0 hpn (fun q hq => s.min'_le q hq)).trans
      (Nat.mul_le_mul_left d hb)
    have hcard := Finset.card_erase_add_one hp
    have hrec := ih (s.erase p) (Finset.erase_ssubset hp) (h.erase hp hp0) (by positivity)
      (by omega) (fun q hq => hs q (Finset.mem_erase.mp hq).2)
    calc
      _ = d * p * B * (∏ q ∈ s.erase p, q) := by
        rw [← Finset.mul_prod_erase s (fun q => q) hp]
        ring
      _ ≤ ((d * B) ^ 2) ^ (2 ^ (s.erase p).card) := by
        apply hrec.trans
        apply Nat.pow_le_pow_left
        rw [sq, mul_right_comm d]
        exact Nat.mul_le_mul_left _ hcut
      _ = _ := by rw [← pow_mul, ← pow_succ', hcard]

theorem Local.omega_bound {n c k : ℕ} (h : Local n c k) (hc : 0 < c) :
    (n.primeFactors.card + c) * n ≤
      (n.primeFactors.card + c) ^ (2 ^ n.primeFactors.card) := by
  obtain ⟨z, _, hz⟩ := h.integer hc
  have hr : residual n.primeFactors n c 1 := ⟨z, by simpa using hz⟩
  have ht := hr.bound hc (by decide) le_rfl (fun p hp => by
    obtain ⟨pr, hd, hn⟩ := Nat.mem_primeFactors.mp hp
    exact ⟨pr.pos, Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd⟩)
  simpa only [one_mul, Nat.prod_primeFactors_of_squarefree h.sqfree] using ht

end Spm.Em
