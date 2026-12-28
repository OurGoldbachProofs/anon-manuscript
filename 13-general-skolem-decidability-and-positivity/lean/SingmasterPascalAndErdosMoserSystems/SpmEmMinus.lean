module

public import SingmasterPascalAndErdosMoserSystems.SpmEmBlocks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm.Em

/-- A local reciprocal condition at all prime divisors. -/
def Local (n c k : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n →
    p - 1 ∣ k ∧ ((n / p : ℕ) : ZMod p) + c = 0 ∧ ¬ p * p ∣ n

theorem Local.sqfree {n c k : ℕ} (h : Local n c k) : Squarefree n :=
  Nat.squarefree_iff_prime_squarefree.mpr fun p hp hd =>
    (h p hp ((dvd_mul_right p p).trans hd)).2.2 hd

theorem Scaled.minus {a m k p : ℕ} (h : Scaled a m k) (hp : Nat.Prime p)
    (hd : p ∣ m - 1) (ha : ¬p ∣ a) :
    p - 1 ∣ k ∧ (((m - 1) / p : ℕ) : ZMod p) + a = 0 ∧ ¬ p * p ∣ m - 1 := by
  have hm := h.1
  have h0 : ((m - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hd
  have h1 : (m : ZMod p) = 1 := by
    rw [Nat.cast_sub hm, Nat.cast_one, sub_eq_zero] at h0
    exact h0
  have h2 : (powers (m - 1) k : ZMod p) = a := by
    have e := congrArg (Nat.cast : ℕ → ZMod p) (powers_succ (m - 1) k)
    rw [Nat.sub_add_cancel hm, h.2.2, Nat.cast_mul, Nat.cast_pow, h1, one_pow, mul_one,
      Nat.cast_add, Nat.cast_pow, h0, zero_pow h.2.1.ne', add_zero] at e
    exact e.symm
  have t := local_test hp hd h.2.1 (h2 ▸ (mt (ZMod.natCast_eq_zero_iff a p).mp ha) :
    (powers (m - 1) k : ZMod p) ≠ 0)
  rw [h2] at t
  exact t

theorem Solution.minus {m k : ℕ} (h : Solution m k) : Local (m - 1) 1 k :=
  fun _ hp hd => h.scaled.minus hp hd hp.not_dvd_one

theorem Local.even {n c k : ℕ} (h : Local n c k) (hn : 2 < n) : Even k := by
  by_contra he
  have sub : n.primeFactors ⊆ {2} := by
    intro p hp
    obtain ⟨pr, hd, _⟩ := Nat.mem_primeFactors.mp hp
    refine Finset.mem_singleton.mpr (by_contra fun hne => he ?_)
    exact even_iff_two_dvd.mpr ((even_iff_two_dvd.mp (pr.even_sub_one hne)).trans
      (h p pr hd).1)
  have b : (∏ p ∈ n.primeFactors, p) ≤ ∏ p ∈ ({2} : Finset ℕ), p :=
    Finset.prod_le_prod_of_subset_of_one_le sub (by simp)
  rw [Nat.prod_primeFactors_of_squarefree h.sqfree, Finset.prod_singleton] at b
  omega

theorem Solution.even {m k : ℕ} (h : Solution m k) (hm : 3 < m) : Even k :=
  h.minus.even (by omega)

end Spm.Em
