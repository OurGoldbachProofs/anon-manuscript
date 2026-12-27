import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ClassGroupRedeiLifting

namespace Pell
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

/-- Orthogonal data at the real place distinguished inside the narrow group. -/
def depth (c : G) (m : ℕ) := ∃ y : G, (2^m : ℕ) • y = c

def vanished (G : Type) [AddCommGroup G] (m : ℕ) :=
  ∀ x : G, x+x = 0 → depth x m → x = 0

theorem kernel_test (π : G →+ H) (c : G) (hc : π c = 0)
    (fib : ∀ x, π x = 0 → x = 0 ∨ x = c) :
    Function.Injective π ↔ c = 0 := by
  constructor
  · exact fun h => h (hc.trans (map_zero π).symm)
  intro h x y eq
  apply sub_eq_zero.mp
  rcases fib (x-y) (by rw [map_sub,eq,sub_self]) with e|e
  · exact e
  exact e.trans h

theorem every_level (c : G) (m : ℕ) (hc : c+c = 0) (v : vanished G m) :
    c = 0 ↔ ∀ j, depth c j := by
  constructor
  · intro h j; exact ⟨0,by simp [h]⟩
  exact fun h => v c hc (h m)

theorem four_suffices (π : G →+ H) (c y : G) (hc : π c = 0)
    (fib : ∀ x, π x = 0 → x = 0 ∨ x = c)
    (order : c+c = 0) (localNorm : y+y = c) (v : vanished G 1) :
    Function.Injective π := by
  apply (kernel_test π c hc fib).mpr
  exact v c order ⟨y,by simpa [two_smul] using localNorm⟩

theorem quartic_obstruction (π : G →+ H) (c : G) (hc : π c = 0)
    (χ : G →+ ZMod 4) (a b : ZMod 4) (atInfinity : χ c = a-b) (h : a ≠ b) :
    ¬ Function.Injective π := by
  intro j
  have e := j (hc.trans (map_zero π).symm)
  rw [e,map_zero] at atInfinity
  exact h (sub_eq_zero.mp atInfinity.symm)

theorem eight_suffices (c : G) (hc : c+c = 0) (v : vanished G 2)
    (dual : ∀ x : G, (∀ χ : G →+ ZMod 4, χ x = 0) → ∃ y, (4:ℕ) • y = x)
    (real : ∀ χ : G →+ ZMod 4, χ c = 0) : c = 0 :=
  v c hc (dual c real)

theorem local_not_integral : (3:ℤ)^2 - 34*1^2 = -5^2 := by norm_num

theorem no_three (x y k : ℤ) (h : x^2 - (3*k)*y^2 = -1) : False := by
  have b : (x : ZMod 3)^2 = -1 := by
    have m := congrArg (fun n : ℤ => (n : ZMod 3)) h
    push_cast at m
    have u : (3 : ZMod 3) = 0 := by decide
    simpa [u] using m
  exact (show ∀ z : ZMod 3, z^2 ≠ -1 by decide) x b

/-- Strict descent by a norm-one unit. -/
theorem descend (D u v : ℤ) (unit : u^2-D*v^2 = 1)
    (small : ∀ x y : ℤ, 0 ≤ x → 0 < y → x^2-D*y^2 = -1 →
      0 ≤ u*y-v*x ∧ u*y-v*x < y) :
    ¬ ∃ x y : ℤ, x^2-D*y^2 = -1 := by
  classical
  rintro ⟨x,y,h⟩
  have existsN : ∃ n : ℕ, ∃ t : ℤ, t^2-D*(n:ℤ)^2 = -1 :=
    ⟨y.natAbs,x,by simpa [Int.natCast_natAbs,sq_abs] using h⟩
  obtain ⟨t,ht⟩ := Nat.find_spec existsN
  let j : ℤ := Nat.find existsN
  change t^2-D*j^2 = -1 at ht
  have hj : 0 < j := by
    have nn : 0 ≤ j := Int.natCast_nonneg _
    by_contra! hn
    rw [le_antisymm hn nn] at ht
    nlinarith [sq_nonneg t]
  have eq : |t|^2-D*j^2 = -1 := by rwa [sq_abs]
  obtain ⟨lo,lt⟩ := small |t| j (abs_nonneg _) hj eq
  have next : (u*|t|-D*v*j)^2 - D*((u*j-v*|t|).toNat:ℤ)^2 = -1 := by
    rw [Int.toNat_of_nonneg lo]
    calc
      _ = (u^2-D*v^2)*(|t|^2-D*j^2) := by ring
      _ = -1 := by rw [unit,eq,one_mul]
  have bound := Nat.find_min' existsN ⟨_,next⟩
  have ht2 : j ≤ ((u*j-v*|t|).toNat : ℤ) := Int.ofNat_le.mpr bound
  rw [Int.toNat_of_nonneg lo] at ht2
  omega

theorem insoluble_small : ¬ ∃ x y : ℤ, x^2-34*y^2 = -1 := by
  apply descend 34 35 6 (by norm_num)
  intro x y hx hy e
  constructor
  · nlinarith [sq_nonneg y]
  nlinarith [show 1 ≤ y^2 by nlinarith]

theorem insoluble_deep : ¬ ∃ x y : ℤ, x^2-514*y^2 = -1 := by
  apply descend 514 4625 204 (by norm_num)
  intro x y hx hy e
  have three : 3 ≤ y := by
    by_contra! h
    interval_cases y
    · by_cases b : x ≤ 22 <;> nlinarith
    by_cases b : x ≤ 45 <;> nlinarith
  constructor
  · nlinarith [sq_nonneg y]
  nlinarith [show 9 ≤ y^2 by nlinarith]

theorem positive_examples :
    (∃ x y : ℤ, x^2-82*y^2 = -1) ∧ (∃ x y : ℤ, x^2-226*y^2 = -1) :=
  ⟨⟨9,1,by norm_num⟩,⟨15,1,by norm_num⟩⟩

end Pell

end ClassGroupRedeiLifting
