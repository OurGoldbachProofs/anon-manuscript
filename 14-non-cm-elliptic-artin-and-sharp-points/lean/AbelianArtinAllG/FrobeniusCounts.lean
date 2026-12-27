import Mathlib.Tactic.NormNum.Prime
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.ByContra

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace AbelianArtinAllG.FrobeniusCounts

/-- Coefficients of the characteristic polynomial up to the middle. -/
def valid (p n₁ n₂ n₃ n₄ a b c d : ℤ) : Prop :=
  a = n₁-p-1 ∧
  2*b = a^2 + (n₂-p^2-1) ∧
  3*c = b*a + a*(n₂-p^2-1)+(n₃-p^3-1) ∧
  4*d = c*a + b*(n₂-p^2-1)+a*(n₃-p^3-1)+(n₄-p^4-1)

theorem dim_four :
    valid 7 13 55 397 2435 5 15 51 157 ∧
    valid 5 10 40 136 592 4 15 42 96 := by
  norm_num [valid]

theorem dim_three :
    (3:ℤ)*11 = 1*(-1)+(-1)*(51-7^2-1)+(379-7^3-1) ∧
    2*(1:ℤ) = (-1)^2+(51-7^2-1) ∧
    (3:ℤ)*22 = 12*3+3*(41-5^2-1)+(111-5^3-1) ∧
    (2:ℤ)*12 = 3^2+(41-5^2-1) := by norm_num

theorem dim_two :
    (2:ℤ)*9 = 3^2+59-7^2-1 ∧ (2:ℤ)*10 = 4^2+30-5^2-1 := by norm_num

theorem prime_orders :
    (1:ℤ)+7^2+3*(1+7)+9 = 83 ∧
    (1:ℤ)+7^3-(1+7^2)+(1+7)+11 = 313 ∧
    (1:ℤ)+7^4+5*(1+7^3)+15*(1+7^2)+51*(1+7)+157 = 5437 := by norm_num

theorem second_orders :
    (1:ℤ)+5^2+4*(1+5)+10 = 60 ∧
    (1:ℤ)+5^3+3*(1+5^2)+12*(1+5)+22 = 298 ∧
    (1:ℤ)+5^4+4*(1+5^3)+15*(1+5^2)+42*(1+5)+96 = 1868 := by norm_num

theorem order_primes : Nat.Prime 83 ∧ Nat.Prime 313 ∧ Nat.Prime 5437 := by
  norm_num

theorem coprime_counts :
    Nat.gcd 83 60 = 1 ∧ Nat.gcd 313 298 = 1 ∧ Nat.gcd 5437 1868 = 1 ∧
    Nat.gcd (9*11*157*83*313*5437) 7 = 1 := by decide

theorem disc_product :
    13*53*347 = (239083 : Nat) ∧ 1283*174091 = (223358753 : Nat) ∧
    9069761*1569457291 = (14234602529077451 : Nat) := by decide

theorem binary_rows (x y z : ℕ) (hx : x < 2) (hy : y < 2) (hz : z < 2)
    (rows : ((x+y)%2 = 0 ∧ (x+z)%2 = 0 ∧ x = 0) ∨
            (x = 0 ∧ z = 0 ∧ (x+y)%2 = 0) ∨ (x = 0 ∧ z = 0 ∧ y = 0)) :
    x = 0 ∧ y = 0 ∧ z = 0 := by omega

theorem scalar_choice (forbidden : Finset ℕ) (small : forbidden.card ≤ 4) :
    ∃ n ∈ Finset.Icc 1 6, n ∉ forbidden := by
  by_contra! h
  have incl : Finset.Icc 1 6 ⊆ forbidden := fun _ hn => h _ hn
  have card := Finset.card_le_card incl
  have h6 : (Finset.Icc 1 6).card = 6 := by decide
  omega

theorem separation_2_3 : ∀ x y z : Fin 3,
    (1*x.val + 1*y.val + 2*z.val) % 3 = 0 ∧
    (1*x.val + 2*y.val + 2*z.val) % 3 = 0 ∧
    (1*x.val + 2*y.val + 1*z.val) % 3 = 0 →
    x.val = 0 ∧ y.val = 0 ∧ z.val = 0 := by
  decide

theorem separation_2_5 : ∀ x y z : Fin 5,
    (1*x.val + 1*y.val + 1*z.val) % 5 = 0 ∧
    (1*y.val + 2*z.val) % 5 = 0 ∧
    (1*x.val + 1*y.val + 4*z.val) % 5 = 0 →
    x.val = 0 ∧ y.val = 0 ∧ z.val = 0 := by
  decide

theorem separation_2_7 : ∀ x y z : Fin 7,
    (1*x.val + 3*y.val + 5*z.val) % 7 = 0 ∧
    (1*x.val + 2*y.val + 1*z.val) % 7 = 0 ∧
    (1*x.val + 6*y.val + 5*z.val) % 7 = 0 →
    x.val = 0 ∧ y.val = 0 ∧ z.val = 0 := by
  decide

theorem separation_3_3 : ∀ x y z : Fin 3,
    (1*x.val + 2*z.val) % 3 = 0 ∧
    (1*x.val + 1*z.val) % 3 = 0 ∧
    (1*y.val) % 3 = 0 →
    x.val = 0 ∧ y.val = 0 ∧ z.val = 0 := by
  decide

theorem separation_3_5 : ∀ x y z : Fin 5,
    (1*x.val + 1*y.val + 3*z.val) % 5 = 0 ∧
    (1*x.val + 2*y.val + 2*z.val) % 5 = 0 ∧
    (1*x.val + 3*y.val + 2*z.val) % 5 = 0 →
    x.val = 0 ∧ y.val = 0 ∧ z.val = 0 := by
  decide

theorem separation_3_7 : ∀ x y z : Fin 7,
    (1*x.val + 3*y.val + 3*z.val) % 7 = 0 ∧
    (1*x.val + 2*y.val + 6*z.val) % 7 = 0 ∧
    (1*x.val + 3*y.val + 1*z.val) % 7 = 0 →
    x.val = 0 ∧ y.val = 0 ∧ z.val = 0 := by
  decide

theorem separation_4_3 : ∀ x y z : Fin 3,
    (1*x.val + 2*y.val) % 3 = 0 ∧
    (1*x.val + 1*y.val + 1*z.val) % 3 = 0 ∧
    (1*x.val + 2*y.val + 1*z.val) % 3 = 0 →
    x.val = 0 ∧ y.val = 0 ∧ z.val = 0 := by
  decide

theorem separation_4_5 : ∀ x y z : Fin 5,
    (1*x.val + 4*y.val + 4*z.val) % 5 = 0 ∧
    (1*x.val + 3*y.val + 4*z.val) % 5 = 0 ∧
    (1*x.val) % 5 = 0 →
    x.val = 0 ∧ y.val = 0 ∧ z.val = 0 := by
  decide

theorem separation_4_7 : ∀ x y z : Fin 7,
    (1*x.val + 6*y.val + 6*z.val) % 7 = 0 ∧
    (1*x.val + 5*y.val + 1*z.val) % 7 = 0 ∧
    (1*x.val + 6*y.val + 3*z.val) % 7 = 0 →
    x.val = 0 ∧ y.val = 0 ∧ z.val = 0 := by
  decide

end AbelianArtinAllG.FrobeniusCounts

#print axioms AbelianArtinAllG.FrobeniusCounts.dim_four
#print axioms AbelianArtinAllG.FrobeniusCounts.dim_three
#print axioms AbelianArtinAllG.FrobeniusCounts.dim_two
#print axioms AbelianArtinAllG.FrobeniusCounts.prime_orders
#print axioms AbelianArtinAllG.FrobeniusCounts.second_orders
#print axioms AbelianArtinAllG.FrobeniusCounts.order_primes
#print axioms AbelianArtinAllG.FrobeniusCounts.coprime_counts
#print axioms AbelianArtinAllG.FrobeniusCounts.disc_product
#print axioms AbelianArtinAllG.FrobeniusCounts.binary_rows
#print axioms AbelianArtinAllG.FrobeniusCounts.scalar_choice
#print axioms AbelianArtinAllG.FrobeniusCounts.separation_2_3
#print axioms AbelianArtinAllG.FrobeniusCounts.separation_2_5
#print axioms AbelianArtinAllG.FrobeniusCounts.separation_2_7
#print axioms AbelianArtinAllG.FrobeniusCounts.separation_3_3
#print axioms AbelianArtinAllG.FrobeniusCounts.separation_3_5
#print axioms AbelianArtinAllG.FrobeniusCounts.separation_3_7
#print axioms AbelianArtinAllG.FrobeniusCounts.separation_4_3
#print axioms AbelianArtinAllG.FrobeniusCounts.separation_4_5
#print axioms AbelianArtinAllG.FrobeniusCounts.separation_4_7
