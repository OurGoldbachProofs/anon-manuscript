module

public import SingmasterPascalAndErdosMoserSystems.SpmEmReciprocal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm.Em

def Primary (n : ℕ) : Prop :=
  1 < n ∧ weight n.primeFactors + 1 / (n : ℚ) = 1

def Giuga (n : ℕ) : Prop :=
  1 < n ∧ ¬n.Prime ∧ ∀ p ∈ n.primeFactors, (((n / p : ℕ) : ZMod p) = 1)

theorem primary_iff {n : ℕ} (hn : 1 < n) : Primary n ↔ numerator n + 1 = n := by
  have hq : (n : ℚ) ≠ 0 := by positivity
  unfold Primary
  rw [and_iff_right hn, ← mul_right_inj' hq, mul_add, weight_numerator, mul_div_cancel₀ _ hq,
    mul_one]
  norm_cast

theorem Primary.sqfree {n : ℕ} (h : Primary n) : Squarefree n := by
  refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp hd => ?_
  have hn := h.1
  have hm := Nat.mem_primeFactors.mpr ⟨hp, (dvd_mul_right p p).trans hd, show n ≠ 0 by omega⟩
  have he := congrArg (Nat.cast : ℕ → ZMod p) ((primary_iff hn).mp h)
  rw [Nat.cast_add, Nat.cast_one, numerator_single hm, (ZMod.natCast_eq_zero_iff _ p).mpr
    (Nat.dvd_div_of_mul_dvd hd), zero_add, (ZMod.natCast_eq_zero_iff _ p).mpr
    ((dvd_mul_right p p).trans hd)] at he
  let : Fact p.Prime := ⟨hp⟩
  exact one_ne_zero he

theorem Local.primary_iff_lt {n k : ℕ} (h : Local n 1 k) (hn : 1 < n) :
    Primary n ↔ weight n.primeFactors + 1 / (n : ℚ) < 2 := by
  obtain ⟨z, hz, hq⟩ := h.integer (by decide)
  rw [Nat.cast_one] at hq
  rw [Primary, and_iff_right hn, hq]
  norm_cast
  omega

theorem Solution.primary_minus_iff {m k : ℕ} (h : Solution m k) (hm : 3 < m) :
    Primary (m - 1) ↔ weight (m - 1).primeFactors + 1 / ((m - 1 : ℕ) : ℚ) < 2 :=
  h.minus.primary_iff_lt (by omega)

theorem giuga_of_eq {n : ℕ} (hn : 1 < n) (hc : ¬n.Prime) (he : numerator n = n + 1) :
    Giuga n := by
  refine ⟨hn, hc, fun p hp => ?_⟩
  rw [← numerator_single hp, he, Nat.cast_add, Nat.cast_one, (ZMod.natCast_eq_zero_iff _ p).mpr
    (Nat.mem_primeFactors.mp hp).2.1, zero_add]

theorem Giuga.sqfree {n : ℕ} (h : Giuga n) : Squarefree n := by
  refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp hd => ?_
  let : Fact p.Prime := ⟨hp⟩
  have hn := h.1
  have ht := h.2.2 p (Nat.mem_primeFactors.mpr ⟨hp, (dvd_mul_right p p).trans hd, by omega⟩)
  rw [(ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_div_of_mul_dvd hd)] at ht
  exact zero_ne_one ht

end Spm.Em
