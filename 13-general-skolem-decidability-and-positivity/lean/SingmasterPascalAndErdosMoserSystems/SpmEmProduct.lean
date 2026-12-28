module

public import SingmasterPascalAndErdosMoserSystems.SpmEmIntersections

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm.Em

def product (m : ℕ) : ℕ := (m - 1) * (m + 1) * ((2 * m - 1) * (2 * m + 1))

def reduced (m : ℕ) : ℕ := product m / 12

theorem support {m : ℕ} (hm : 3 < m) : (product m).primeFactors = moserPrimes m := by
  have h1 : 0 < m - 1 := by omega
  have h2 : 0 < 2 * m - 1 := by omega
  rw [product, Nat.primeFactors_mul (by positivity) (by positivity),
    Nat.primeFactors_mul (by omega) (by omega), Nat.primeFactors_mul (by omega) (by omega)]
  rfl

theorem Solution.near_product {m k : ℕ} (h : Solution m k) (hm : 3 < m) :
    (∏ p ∈ nearPrimes m, p) * 2 = (m - 1) * ((m + 1) / 2) := by
  have he := Finset.prod_union_inter (s₁ := (m - 1).primeFactors) (s₂ := (m + 1).primeFactors)
    (f := fun p => p)
  rw [h.near_overlap hm, Finset.prod_singleton, Nat.prod_primeFactors_of_squarefree h.minus.sqfree,
    ← h.half_support, Nat.prod_primeFactors_of_squarefree h.plus.sqfree, h.half_support] at he
  exact he

theorem Solution.far_product {m k : ℕ} (h : Solution m k) (hm : 3 < m) :
    (∏ p ∈ farPrimes m, p) = (2 * m - 1) * (2 * m + 1) := by
  have he := Finset.prod_union_inter (s₁ := (2 * m - 1).primeFactors)
    (s₂ := (2 * m + 1).primeFactors) (f := fun p => p)
  rw [far_disjoint hm, Finset.prod_empty, mul_one,
    Nat.prod_primeFactors_of_squarefree (h.double_minus hm).sqfree,
    Nat.prod_primeFactors_of_squarefree (h.double_plus hm).sqfree] at he
  exact he

theorem Solution.product_eq {m k : ℕ} (h : Solution m k) (hm : 3 < m) :
    product m = (∏ p ∈ moserPrimes m, p) * 12 := by
  have he := Finset.prod_union_inter (s₁ := nearPrimes m) (s₂ := farPrimes m) (f := fun p => p)
  rw [h.cross_overlap hm, Finset.prod_singleton, h.far_product hm] at he
  have hr := h.mod_eight
  have hd : (m + 1) / 2 * 2 = m + 1 := by omega
  calc
    product m = ((m - 1) * ((m + 1) / 2)) * 2 * ((2 * m - 1) * (2 * m + 1)) := by
      rw [mul_assoc (m - 1) ((m + 1) / 2), hd]; rfl
    _ = (∏ p ∈ nearPrimes m, p) * ((2 * m - 1) * (2 * m + 1)) * 4 := by
      rw [← h.near_product hm]; ring
    _ = _ := by rw [← he, mul_assoc]; rfl

theorem Solution.reduced_eq {m k : ℕ} (h : Solution m k) (hm : 3 < m) :
    reduced m = ∏ p ∈ moserPrimes m, p := Nat.div_eq_of_eq_mul_left (by decide) (h.product_eq hm)

theorem Solution.reduced_sqfree {m k : ℕ} (h : Solution m k) (hm : 3 < m) :
    Squarefree (reduced m) := by
  rw [h.reduced_eq hm, ← support hm]
  exact Nat.squarefree_prod_primeFactors _

theorem Solution.reduced_support {m k : ℕ} (h : Solution m k) (hm : 3 < m) :
    (reduced m).primeFactors = moserPrimes m := by
  rw [h.reduced_eq hm, ← support hm, Nat.primeFactors_prod_primeFactors]

theorem Solution.product_lt {m k : ℕ} (h : Solution m k) (hm : 3 < m) :
    (∏ p ∈ moserPrimes m, p) * 3 < m ^ 4 := by
  have h1 : (m - 1) * (m + 1) < m ^ 2 := by
    cases m with
    | zero => omega
    | succ m => simp only [Nat.succ_sub_one]; nlinarith
  have h2 : (2 * m - 1) * (2 * m + 1) < (2 * m) ^ 2 := by
    generalize he : 2 * m = t
    cases t with
    | zero => omega
    | succ t => simp only [Nat.succ_sub_one]; nlinarith
  have he : product m < m ^ 4 * 4 := by
    rw [product, show m ^ 4 * 4 = m ^ 2 * (2 * m) ^ 2 by ring]
    exact Nat.mul_lt_mul_of_lt_of_lt h1 h2
  rw [h.product_eq hm] at he
  omega

end Spm.Em
