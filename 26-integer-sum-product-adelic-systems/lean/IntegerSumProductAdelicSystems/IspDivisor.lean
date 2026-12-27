import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace IntegerSumProductAdelicSystems

def pairs {α β : Type*} [DecidableEq β] (A B : Finset α) (f : α → α → β) : Finset β :=
  (A ×ˢ B).image (fun x => f x.1 x.2)

def dmax (H : ℕ) : ℕ := (Finset.range (H + 1)).sup fun n => n.divisors.card

theorem divisor_le_dmax {n H : ℕ} (h : n ≤ H) : n.divisors.card ≤ dmax H :=
  Finset.le_sup (f := fun m : ℕ => m.divisors.card) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

theorem product_fiber_bound (S : Finset (ℕ × ℕ)) (n : ℕ) (hn : n ≠ 0) :
    (S.filter fun x => x.1 * x.2 = n).card ≤ n.divisors.card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro x hx
    have he := (Finset.mem_filter.mp hx).2
    exact Nat.mem_divisors.mpr ⟨⟨x.2, he.symm⟩, hn⟩
  · intro x hx y hy h
    have h₁ := (Finset.mem_filter.mp hx).2
    have h₂ := (Finset.mem_filter.mp hy).2
    change x.1 = y.1 at h
    have hp : 0 < x.1 := Nat.pos_of_ne_zero fun e => hn (by rw [← h₁, e, zero_mul])
    exact Prod.ext h (Nat.eq_of_mul_eq_mul_left hp (by rw [h₁, h, h₂]))

theorem global_height_divisor (A B : Finset ℕ) (M N : ℕ)
    (ha : ∀ a ∈ A, 0 < a ∧ a ≤ M) (hb : ∀ b ∈ B, 0 < b ∧ b ≤ N) :
    A.card * B.card ≤ dmax (M * N) * (pairs A B (· * ·)).card := by
  rw [← Finset.card_product]
  apply Finset.card_le_mul_card_image
  intro z hz
  obtain ⟨⟨x,y⟩, h, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp h
  exact (product_fiber_bound _ _ (Nat.mul_pos (ha x hx).1 (hb y hy).1).ne').trans
    (divisor_le_dmax (Nat.mul_le_mul (ha x hx).2 (hb y hy).2))

theorem prime_cost (e k p : ℕ) (hk : 0 < k) (hp : 2 ≤ p) :
    (e + 1) ^ k ≤ (if p < 2 ^ k then k ^ k else 1) * p ^ e := by
  split
  · have he : e + 1 ≤ k * (e / k + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      have := Nat.div_add_mod e k
      have := Nat.mod_lt e hk
      omega
    calc
      _ ≤ (k * 2 ^ (e / k)) ^ k :=
        Nat.pow_le_pow_left (he.trans (Nat.mul_le_mul_left _ Nat.lt_two_pow_self)) _
      _ = k ^ k * 2 ^ (e / k * k) := by rw [mul_pow, pow_mul]
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hp _).trans
        (Nat.pow_le_pow_right (by omega) (Nat.div_mul_le_self e k)))
  · rename_i h
    rw [one_mul]
    calc
      _ ≤ (2 ^ e) ^ k := Nat.pow_le_pow_left Nat.lt_two_pow_self _
      _ = (2 ^ k) ^ e := by rw [← pow_mul, ← pow_mul, Nat.mul_comm e k]
      _ ≤ _ := Nat.pow_le_pow_left (le_of_not_gt h) _

theorem divisor_power_bound (n k : ℕ) (hk : 0 < k) :
    n.divisors.card ^ k ≤ (k ^ k) ^ (2 ^ k) * n := by
  by_cases hn : n = 0
  · simp [hn, hk.ne']
  rw [Nat.card_divisors hn, ← Finset.prod_pow]
  have hc : (n.primeFactors.filter fun p => p < 2 ^ k).card ≤ 2 ^ k := by
    apply le_trans (b := (Finset.range (2 ^ k)).card) _ (Finset.card_range _).le
    exact Finset.card_le_card fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  calc
    _ ≤ ∏ p ∈ n.primeFactors,
        (if p < 2 ^ k then k ^ k else 1) * p ^ n.factorization p :=
      Finset.prod_le_prod fun p hp => prime_cost _ _ p hk (Nat.prime_of_mem_primeFactors hp).two_le
    _ = (k ^ k) ^ (n.primeFactors.filter fun p => p < 2 ^ k).card * n := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const,
        ← Nat.prod_primeFactors_pow_factorization hn]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.pow_pos hk) hc)

theorem dmax_power_bound (H k : ℕ) (hk : 0 < k) :
    dmax H ^ k ≤ (k ^ k) ^ (2 ^ k) * H := by
  obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup (Finset.range (H + 1))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ (fun n => n.divisors.card)
  unfold dmax
  rw [he]
  exact (divisor_power_bound a k hk).trans
    (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (Finset.mem_range.mp ha)))

theorem square_le_two_pow (k : ℕ) (hk : 4 ≤ k) : k * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    nlinarith only [hk, ih]

theorem small_prime_overhead (k : ℕ) (hk : 4 ≤ k) :
    (k ^ k) ^ (2 ^ k) ≤ 2 ^ (4 ^ k) := by
  calc
    _ ≤ ((2 ^ k) ^ k) ^ (2 ^ k) :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) _
    _ = 2 ^ (k * k * 2 ^ k) := by rw [pow_mul, pow_mul]
    _ ≤ 2 ^ (2 ^ k * 2 ^ k) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (square_le_two_pow k hk))
    _ = _ := by rw [← mul_pow]; rfl

theorem effective_height_rate (A : Finset ℕ) (M k B : ℕ)
    (ha : ∀ a ∈ A, 0 < a ∧ a ≤ M) (hk : 4 ≤ k)
    (hn : 2 ^ (4 ^ k) ≤ A.card) (hm : M * M ≤ A.card ^ B) :
    (A.card ^ 2) ^ k ≤ A.card ^ (B + 1) * (pairs A A (· * ·)).card ^ k := by
  have hd := dmax_power_bound (M * M) k (by omega)
  have hu := hd.trans (Nat.mul_le_mul ((small_prime_overhead k hk).trans hn) hm)
  rw [Nat.mul_comm A.card, ← pow_succ] at hu
  have h := Nat.pow_le_pow_left (global_height_divisor A A M M ha ha) k
  rw [mul_pow (dmax _)] at h
  rw [sq]
  exact h.trans (Nat.mul_le_mul_right _ hu)

theorem subcritical_height (A : Finset ℕ) (M k B m : ℕ)
    (ha : ∀ a ∈ A, 0 < a ∧ a ≤ M) (hk : 4 ≤ k)
    (hn : 2 ^ (4 ^ k) ≤ A.card) (hm : M * M ≤ A.card ^ B)
    (hbudget : (B + 1) * m ≤ k) :
    A.card ^ (2 * m) ≤ A.card * (pairs A A (· * ·)).card ^ m := by
  have h := Nat.pow_le_pow_left (effective_height_rate A M k B ha hk hn hm) m
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at h
  have hp : 0 < A.card := lt_of_lt_of_le (Nat.pow_pos (by decide)) hn
  apply le_of_not_gt
  intro he
  have ht := Nat.pow_lt_pow_left he (show k ≠ 0 by omega)
  rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_assoc, Nat.mul_comm m k] at ht
  exact (not_le_of_gt ht) (h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp hbudget)))

end IntegerSumProductAdelicSystems
