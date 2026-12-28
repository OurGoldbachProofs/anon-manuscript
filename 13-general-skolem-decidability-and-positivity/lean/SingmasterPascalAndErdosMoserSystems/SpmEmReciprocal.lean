module

public import SingmasterPascalAndErdosMoserSystems.SpmEmMinus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm.Em

def weight (s : Finset ℕ) : ℚ := ∑ p ∈ s, 1 / (p : ℚ)

def numerator (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, n / p

theorem weight_mono {s t : Finset ℕ} (h : s ⊆ t) : weight s ≤ weight t :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)

theorem weight_union (s t : Finset ℕ) :
    weight (s ∪ t) + weight (s ∩ t) = weight s + weight t :=
  Finset.sum_union_inter

theorem weight_numerator (n : ℕ) :
    (n : ℚ) * weight n.primeFactors = numerator n := by
  rw [weight, numerator, Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨pr, hd, _⟩ := Nat.mem_primeFactors.mp hp
  rw [Nat.cast_div hd (by exact_mod_cast pr.ne_zero), ← mul_div_assoc, mul_one]

theorem numerator_single {p n : ℕ} (hp : p ∈ n.primeFactors) :
    (numerator n : ZMod p) = ((n / p : ℕ) : ZMod p) := by
  rw [numerator, Nat.cast_sum]
  refine Finset.sum_eq_single_of_mem p hp fun q hq hne => ?_
  obtain ⟨pp, pd, _⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨qp, qd, _⟩ := Nat.mem_primeFactors.mp hq
  rw [ZMod.natCast_eq_zero_iff, Nat.dvd_div_iff_mul_dvd qd]
  exact ((Nat.coprime_primes qp pp).mpr hne).mul_dvd_of_dvd_of_dvd qd pd

theorem squarefree_reciprocal_iff {n c : ℕ} (hs : Squarefree n) (hc : 0 < c) :
    n ∣ numerator n + c ↔ ∀ p ∈ n.primeFactors, (((n / p : ℕ) : ZMod p) + c) = 0 := by
  have hnf := Nat.prod_primeFactors_of_squarefree hs
  have ht := Nat.prod_primeFactors_dvd_iff (n := n) (k := numerator n + c) (by omega)
  rw [hnf] at ht
  rw [ht]
  constructor
  · intro h p hp
    rw [← numerator_single hp, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    exact (Nat.mem_primeFactors.mp (h hp)).2.1
  intro h p hp
  have hd := h p hp
  rw [← numerator_single hp, ← Nat.cast_add, ZMod.natCast_eq_zero_iff] at hd
  exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1, hd, by omega⟩

theorem Local.divides {n c k : ℕ} (h : Local n c k) (hc : 0 < c) : n ∣ numerator n + c := by
  apply (squarefree_reciprocal_iff h.sqfree hc).mpr
  intro p hp
  obtain ⟨pr, hd, _⟩ := Nat.mem_primeFactors.mp hp
  exact (h p pr hd).2.1

theorem Local.integer {n c k : ℕ} (h : Local n c k) (hc : 0 < c) :
    ∃ z : ℕ, 0 < z ∧ weight n.primeFactors + (c : ℚ) / n = z := by
  obtain ⟨z, hz⟩ := h.divides hc
  refine ⟨z, Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hz; omega), ?_⟩
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast h.sqfree.ne_zero
  apply mul_left_cancel₀ hn
  rw [mul_add, weight_numerator, mul_div_cancel₀ _ hn]
  exact_mod_cast hz

theorem Local.lower {n c k : ℕ} (h : Local n c k) (hc : 0 < c) :
    1 ≤ weight n.primeFactors + (c : ℚ) / n := by
  obtain ⟨z, hz, hq⟩ := h.integer hc
  rw [hq]
  exact_mod_cast hz

end Spm.Em
