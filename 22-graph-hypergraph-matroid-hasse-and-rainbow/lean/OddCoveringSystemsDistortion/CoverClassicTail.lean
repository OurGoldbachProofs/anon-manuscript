import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddCoveringSystemsDistortion

/-- A two-level schedule for the product of second moments. -/
def classicDelta (p : ℕ) : ℚ := if p ≤ 6400 then 1 / 5 else 1 / 8

def classicFactor (p : ℕ) : ℚ :=
  1 + (3 * (p : ℚ) - 1) / ((1 - classicDelta p) * ((p : ℚ) - 1)^2)

def classicLoss (p : ℕ) : ℚ :=
  1 / (4 * classicDelta p * (1 - classicDelta p) * ((p : ℚ) - 1)^2)

def classicCost : List ℕ → ℚ
  | [] => 0
  | p :: ps => classicLoss p + classicFactor p * classicCost ps

theorem classicDelta_bounds (p : ℕ) : 0 < classicDelta p ∧ classicDelta p ≤ 1 / 2 := by
  unfold classicDelta
  split <;> norm_num

theorem classicFactor_nonneg {p : ℕ} (h : 5 ≤ p) : 0 ≤ classicFactor p := by
  have hp : (5 : ℚ) ≤ p := by exact_mod_cast h
  have hu : 0 ≤ 3 * (p : ℚ) - 1 := by linarith
  have hd : 0 ≤ 1 - classicDelta p := by linarith [(classicDelta_bounds p).2]
  unfold classicFactor
  positivity

theorem classicTotient : Nat.totient 210 = 48 := by
  rw [show 210 = 2 * (3 * (5 * 7)) from rfl,
    Nat.totient_mul (by decide), Nat.totient_mul (by decide),
    Nat.totient_mul (by decide), Nat.totient_prime (by decide),
    Nat.totient_prime (by decide), Nat.totient_prime (by decide),
    Nat.totient_prime (by decide)]

/-- The number of preceding primes in any chosen increasing list is enough. -/
theorem classicPrimeIndex {p j : ℕ} (h : 6401 ≤ p)
    (hj : Nat.primeCounting' 6401 + j ≤ Nat.primeCounting' p) :
    6190 + 35 / 8 * (j : ℚ) ≤ p - (1 : ℚ) := by
  have hπ := Nat.primeCounting'_add_le (a := 210) (k := 6401)
    (by decide) (by decide) (p - 6401)
  rw [classicTotient, Nat.add_sub_of_le h] at hπ
  have hnat : 8 * 6190 + 35 * j + 8 ≤ 8 * p := by omega
  have hrat : (8 : ℚ) * 6190 + 35 * j + 8 ≤ 8 * p := by exact_mod_cast hnat
  linarith

def classicPotential (j : ℕ) : ℚ := (5 / 2) / (6190 + 35 / 8 * (j : ℚ))

theorem classicEnvelope {x y : ℚ} (hx : 6190 ≤ x) (hy : x ≤ y) :
    16 / (7 * y ^ 2) + (1 + (8 / 7) * (3 + 2 / y) / y) *
      ((5 / 2) / (x + 35 / 8)) ≤ (5 / 2) / x := by
  have hxp : 0 < x := by linarith
  have hyp : 0 < y := by linarith
  calc
    _ ≤ 16 / (7 * x ^ 2) + (1 + (8 / 7) * (3 + 2 / x) / x) *
          ((5 / 2) / (x + 35 / 8)) := by gcongr
    _ ≤ _ := by
      field_simp
      linarith

theorem classicTailStep {p j : ℕ} (h : 6401 ≤ p)
    (hj : Nat.primeCounting' 6401 + j ≤ Nat.primeCounting' p) :
    classicLoss p + classicFactor p * classicPotential (j+1) ≤ classicPotential j := by
  have hp : (6401 : ℚ) ≤ p := by exact_mod_cast h
  have hpos : 0 < (p : ℚ) - 1 := by linarith
  have hd : classicDelta p = 1/8 := by simp [classicDelta, show ¬ p ≤ 6400 from by omega]
  have hfactor : classicFactor p =
      1 + (8 / 7) * (3 + 2 / ((p : ℚ) - 1)) / ((p : ℚ) - 1) := by
    unfold classicFactor
    rw [hd]
    field_simp
    ring
  have hloss : classicLoss p = 16 / (7 * ((p : ℚ) - 1) ^ 2) := by
    unfold classicLoss
    rw [hd]
    field_simp
    ring
  rw [hfactor, hloss, classicPotential, classicPotential, Nat.cast_add, Nat.cast_one,
    mul_add (35 / 8 : ℚ), mul_one, ← add_assoc (6190 : ℚ)]
  exact classicEnvelope (by linarith [Nat.cast_nonneg (α := ℚ) j]) (classicPrimeIndex h hj)

theorem classicTailBound (ps : List ℕ) (hs : ps.Pairwise (· < ·))
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ 6401 ≤ p) (j : ℕ)
    (hj : ∀ p ∈ ps, Nat.primeCounting' 6401 + j ≤ Nat.primeCounting' p) :
    classicCost ps ≤ classicPotential j := by
  induction ps generalizing j with
  | nil =>
    rw [classicCost, classicPotential]
    positivity
  | cons p ps ih =>
    obtain ⟨hpq, hs'⟩ := List.pairwise_cons.mp hs
    obtain ⟨pp, h⟩ := hp p (by simp)
    have hp' := hj p (by simp)
    have hn : ∀ q ∈ ps, Nat.primeCounting' 6401 + (j+1) ≤ Nat.primeCounting' q := by
      intro q hq
      have hm := Nat.monotone_primeCounting' (show p+1 ≤ q from hpq q hq)
      have hh : Nat.primeCounting' (p+1) = Nat.primeCounting' p + 1 :=
        Nat.count_succ_eq_succ_count pp
      omega
    rw [classicCost]
    exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (ih hs' (fun q hq => hp q (List.mem_cons_of_mem _ hq)) (j+1) hn)
      (classicFactor_nonneg (by omega))) _) (classicTailStep h hp')

end OddCoveringSystemsDistortion

#print axioms OddCoveringSystemsDistortion.classicDelta_bounds
#print axioms OddCoveringSystemsDistortion.classicFactor_nonneg
#print axioms OddCoveringSystemsDistortion.classicTotient
#print axioms OddCoveringSystemsDistortion.classicPrimeIndex
#print axioms OddCoveringSystemsDistortion.classicEnvelope
#print axioms OddCoveringSystemsDistortion.classicTailStep
#print axioms OddCoveringSystemsDistortion.classicTailBound
