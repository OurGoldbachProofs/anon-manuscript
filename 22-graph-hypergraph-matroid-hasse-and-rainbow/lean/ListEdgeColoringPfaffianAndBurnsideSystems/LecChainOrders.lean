import ListEdgeColoringPfaffianAndBurnsideSystems.LecChainMass

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Chain

/- Upper bounds on the remaining stabilizer valuation, indexed by the
number of fixed points. Only jumps in the decreasing sequence are stored. -/

theorem order_50_at_2 : (2 : ℤ) ^ 35 ∣ Rounds.signed (Fin 49) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact signed_dvd (L := fun i => if i ≤ 1 then 11 else if i ≤ 5 then 7 else if i ≤ 7 then 6 else if i ≤ 17 then 5 else if i ≤ 21 then 2 else if i ≤ 23 then 1 else 0)
    (by decide +kernel) (by decide +kernel)

theorem order_50_at_3 : (3 : ℤ) ^ 19 ∣ Rounds.signed (Fin 49) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact signed_dvd (L := fun i => if i ≤ 1 then 3 else if i ≤ 13 then 2 else if i ≤ 19 then 1 else 0)
    (by decide +kernel) (by decide +kernel)

theorem order_50_at_5 : (5 : ℤ) ^ 8 ∣ Rounds.signed (Fin 49) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact signed_dvd (L := fun i => if i ≤ 9 then 2 else if i ≤ 19 then 1 else 0)
    (by decide +kernel) (by decide +kernel)

theorem order_50_at_7 : (7 : ℤ) ^ 4 ∣ Rounds.signed (Fin 49) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact signed_dvd (L := fun i => if i ≤ 0 then 4 else if i ≤ 7 then 2 else if i ≤ 21 then 1 else 0)
    (by decide +kernel) (by decide +kernel)

theorem order_56_at_2 : (2 : ℤ) ^ 38 ∣ Rounds.signed (Fin 55) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact signed_dvd (L := fun i => if i ≤ 1 then 12 else if i ≤ 3 then 11 else if i ≤ 7 then 9 else if i ≤ 11 then 7 else if i ≤ 23 then 5 else if i ≤ 27 then 2 else 0)
    (by decide +kernel) (by decide +kernel)

theorem order_56_at_3 : (3 : ℤ) ^ 20 ∣ Rounds.signed (Fin 55) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact signed_dvd (L := fun i => if i ≤ 1 then 6 else if i ≤ 7 then 3 else if i ≤ 19 then 2 else if i ≤ 25 then 1 else 0)
    (by decide +kernel) (by decide +kernel)

theorem order_56_at_5 : (5 : ℤ) ^ 9 ∣ Rounds.signed (Fin 55) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact signed_dvd (L := fun i => if i ≤ 0 then 4 else if i ≤ 5 then 3 else if i ≤ 25 then 1 else 0)
    (by decide +kernel) (by decide +kernel)

theorem order_56_at_7 : (7 : ℤ) ^ 6 ∣ Rounds.signed (Fin 55) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact signed_dvd (L := fun i => if i ≤ 13 then 2 else if i ≤ 27 then 1 else 0)
    (by decide +kernel) (by decide +kernel)

theorem order_64_at_2 : (2 : ℤ) ^ 42 ∣ Rounds.signed (Fin 63) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact signed_dvd (L := fun i => if i ≤ 1 then 15 else if i ≤ 3 then 14 else if i ≤ 7 then 12 else if i ≤ 15 then 9 else if i ≤ 31 then 5 else 0)
    (by decide +kernel) (by decide +kernel)

theorem order_64_at_3 : (3 : ℤ) ^ 22 ∣ Rounds.signed (Fin 63) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact signed_dvd (L := fun i => if i ≤ 0 then 8 else if i ≤ 3 then 6 else if i ≤ 9 then 5 else if i ≤ 27 then 2 else 0)
    (by decide +kernel) (by decide +kernel)

theorem order_64_at_5 : (5 : ℤ) ^ 11 ∣ Rounds.signed (Fin 63) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact signed_dvd (L := fun i => if i ≤ 3 then 3 else if i ≤ 13 then 2 else if i ≤ 23 then 1 else 0)
    (by decide +kernel) (by decide +kernel)

theorem order_64_at_7 : (7 : ℤ) ^ 7 ∣ Rounds.signed (Fin 63) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact signed_dvd (L := fun i => if i ≤ 0 then 3 else if i ≤ 7 then 2 else if i ≤ 21 then 1 else 0)
    (by decide +kernel) (by decide +kernel)

theorem order_76_at_2 : (2 : ℤ) ^ 57 ∣ Rounds.signed (Fin 75) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact signed_dvd (L := fun i => if i ≤ 1 then 14 else if i ≤ 3 then 13 else if i ≤ 5 then 11 else if i ≤ 11 then 10 else if i ≤ 15 then 5 else if i ≤ 27 then 4 else if i ≤ 35 then 3 else if i ≤ 37 then 1 else 0)
    (by decide +kernel) (by decide +kernel)

theorem order_76_at_3 : (3 : ℤ) ^ 28 ∣ Rounds.signed (Fin 75) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact signed_dvd (L := fun i => if i ≤ 0 then 7 else if i ≤ 3 then 6 else if i ≤ 9 then 4 else if i ≤ 21 then 3 else if i ≤ 33 then 1 else 0)
    (by decide +kernel) (by decide +kernel)

theorem order_76_at_5 : (5 : ℤ) ^ 13 ∣ Rounds.signed (Fin 75) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact signed_dvd (L := fun i => if i ≤ 0 then 5 else if i ≤ 5 then 3 else if i ≤ 25 then 2 else if i ≤ 35 then 1 else 0)
    (by decide +kernel) (by decide +kernel)

theorem order_76_at_7 : (7 : ℤ) ^ 9 ∣ Rounds.signed (Fin 75) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact signed_dvd (L := fun i => if i ≤ 5 then 2 else if i ≤ 33 then 1 else 0)
    (by decide +kernel) (by decide +kernel)

theorem order_92_at_2 : (2 : ℤ) ^ 72 ∣ Rounds.signed (Fin 91) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact signed_dvd (L := fun i => if i ≤ 1 then 14 else if i ≤ 3 then 13 else if i ≤ 5 then 11 else if i ≤ 11 then 10 else if i ≤ 19 then 7 else if i ≤ 27 then 6 else if i ≤ 43 then 4 else if i ≤ 45 then 1 else 0)
    (by decide +kernel) (by decide +kernel)

theorem order_92_at_3 : (3 : ℤ) ^ 38 ∣ Rounds.signed (Fin 91) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact signed_dvd (L := fun i => if i ≤ 1 then 6 else if i ≤ 13 then 4 else if i ≤ 37 then 3 else if i ≤ 43 then 1 else 0)
    (by decide +kernel) (by decide +kernel)

theorem order_92_at_5 : (5 : ℤ) ^ 17 ∣ Rounds.signed (Fin 91) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact signed_dvd (L := fun i => if i ≤ 1 then 4 else if i ≤ 11 then 3 else if i ≤ 41 then 2 else 0)
    (by decide +kernel) (by decide +kernel)

theorem order_92_at_7 : (7 : ℤ) ^ 11 ∣ Rounds.signed (Fin 91) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact signed_dvd (L := fun i => if i ≤ 0 then 3 else if i ≤ 7 then 2 else if i ≤ 35 then 1 else 0)
    (by decide +kernel) (by decide +kernel)

end Lec.Chain
