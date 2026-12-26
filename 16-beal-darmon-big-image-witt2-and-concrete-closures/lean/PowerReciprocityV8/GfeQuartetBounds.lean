import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

namespace FourPrimePowerSums

/-- A support order at least four has k possible residual orders.
The rest can be absorbed in the base of the target power. -/
theorem reduceOrder (p x k n : ℕ) (hk : 0 < k) :
    ∃ r < k, ∃ y : ℕ, p ^ (4 + n) * x ^ k = p ^ (4 + r) * y ^ k := by
  refine ⟨n % k, Nat.mod_lt n hk, p ^ (n / k) * x, ?_⟩
  rw [mul_pow, ← mul_assoc, ← pow_mul, ← pow_add, Nat.add_assoc, Nat.mul_comm (n / k),
    Nat.mod_add_div]

/-- Ties in minimum exponent are resolved by largest truncated coefficient. -/
theorem strictLower (a b k e : ℕ) (he : k ≤ e) (tie : k = e → b ≤ a)
    (hab : a < b) : k + 1 ≤ e := by
  exact Nat.lt_of_le_of_ne he (fun h => (Nat.not_le_of_gt hab) (tie h))

theorem descriptorCount :
    ((4 * 3 * (1 + 4 * 3)^3 + 4 * (1 + 4)^3) / 2 : ℕ) = 13432 ∧
    ((5 + 4) * 13432 : ℕ) = 120888 := by decide +kernel

theorem machineBounds :
    (2:ℕ)^134 + 2^134 < 2^192 ∧
    ((2:ℕ)^27)^5 > 2^134 ∧
    4654685482^2 < (2:ℕ)^65 ∧
    73786976294838206463 < (2:ℕ)^66 ∧
    2^199 < (2:ℕ)^256 := by decide +kernel

theorem fifthClass25 (x : Fin 25) :
    x.val % 5 ≠ 0 → x.val ^ 5 % 25 ∈ [1,7,18,24] := by
  revert x
  decide +kernel

theorem fifthClass11 (x : Fin 11) :
    x.val ^ 5 % 11 ∈ [0,1,10] := by
  revert x
  decide +kernel

/-- Both signs of a fifth power are fifth powers. -/
theorem blockedAt25 :
    ∀ x ∈ [1,7,18,24], ∀ y ∈ [1,7,18,24], ∀ z ∈ [1,7,18,24],
      ∀ r ∈ ([(210,1,1),(30,1,7),(18,5,7),(60,1,7),(126,1,5),
        (35,1,18),(420,1,1),(90,1,7),(28,3,5),(630,1,1)] : List (ℕ × ℕ × ℕ)),
        (r.1*x + r.2.1*y + r.2.2*z) % 25 ≠ 0 := by decide +kernel

theorem blockedAt11 :
    ∀ x ∈ [0,1,10], ∀ y ∈ [0,1,10], ∀ z ∈ [0,1,10],
      ∀ r ∈ ([(105,1,2),(21,2,5),(42,1,5),(35,1,6),(45,2,7),(315,1,2),
        (10,9,7),(35,1,18),(90,1,7),(70,1,9)] : List (ℕ × ℕ × ℕ)),
        (x ≠ 0 ∨ y ≠ 0) → (r.1*x + r.2.1*y + r.2.2*z) % 11 ≠ 0 := by decide +kernel

theorem mixedWitness :
    (3:ℕ)^7 + 73 * 2^6 = 19^3 ∧ Nat.Coprime (3^7) (73*2^6) ∧
    (3:ℕ)^4 + 43 * 5^5 = 2^3 * 7^5 ∧ Nat.Coprime (3^4) (43*5^5) := by decide +kernel

/-- The ordered pair (x,y) stands for x+y=z. Divisibility checks all three supports. -/
def smoothRow (m : ℕ) (r : ℕ × ℕ) : Prop :=
  0 < r.1 ∧ r.1 ≤ r.2 ∧ Nat.Coprime r.1 r.2 ∧
  r.1 ∣ m^14 ∧ r.2 ∣ m^14 ∧ (r.1 + r.2) ∣ m^14

instance (m : ℕ) (r : ℕ × ℕ) : Decidable (smoothRow m r) := by
  unfold smoothRow
  infer_instance

def rows210 : List (ℕ × ℕ) :=
  [(1,1), (1,2), (1,3), (1,4), (1,5), (1,6),
   (1,7), (1,8), (1,9), (1,14), (1,15), (1,20),
   (1,24), (1,27), (1,35), (1,48), (1,49), (1,63),
   (1,80), (1,125), (1,224), (1,2400), (1,4374), (2,3),
   (2,5), (2,7), (2,25), (2,243), (3,4), (3,5),
   (3,7), (3,25), (3,32), (3,125), (4,5), (4,21),
   (4,45), (5,7), (5,9), (5,16), (5,27), (5,49),
   (5,1024), (7,8), (7,9), (7,18), (7,20), (7,25),
   (7,128), (7,243), (8,27), (9,16), (9,40), (15,49),
   (24,25), (25,56), (27,98), (32,49), (32,343), (49,576),
   (64,125), (81,175), (100,243)]

theorem verify210 :
    rows210.length = 63 ∧ rows210.Nodup ∧
    ∀ row ∈ rows210, smoothRow 210 row := by decide +kernel

def rows330 : List (ℕ × ℕ) :=
  [(1,1), (1,2), (1,3), (1,4), (1,5), (1,8),
   (1,9), (1,10), (1,11), (1,15), (1,24), (1,32),
   (1,44), (1,54), (1,80), (1,99), (1,120), (1,242),
   (2,3), (2,9), (2,25), (3,5), (3,8), (3,22),
   (3,125), (4,5), (4,11), (4,121), (5,6), (5,11),
   (5,22), (5,27), (8,25), (9,11), (9,16), (9,55),
   (11,16), (11,25), (11,64), (25,96), (25,704), (32,243),
   (40,81), (44,81), (81,1250), (121,135), (625,2048)]

theorem verify330 :
    rows330.length = 47 ∧ rows330.Nodup ∧
    ∀ row ∈ rows330, smoothRow 330 row := by decide +kernel

#print axioms reduceOrder
#print axioms strictLower
#print axioms descriptorCount
#print axioms machineBounds
#print axioms fifthClass25
#print axioms fifthClass11
#print axioms blockedAt25
#print axioms blockedAt11
#print axioms mixedWitness
#print axioms verify210
#print axioms verify330

end FourPrimePowerSums
