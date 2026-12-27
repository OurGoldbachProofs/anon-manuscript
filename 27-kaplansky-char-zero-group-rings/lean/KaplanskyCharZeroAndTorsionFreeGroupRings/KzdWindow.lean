import KaplanskyCharZeroAndTorsionFreeGroupRings.KzdGardam
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace KaplanskyCharZeroAndTorsionFreeGroupRings

abbrev IntegralP := MonoidAlgebra ℤ P

def five : List P := [⟨(-1,-1,1),.e⟩, ⟨(-1,0,0),.e⟩, ⟨(-1,1,-1),.e⟩,
  ⟨(-2,-1,-1),.a⟩, ⟨(-2,0,0),.a⟩]

def hitFive (g : P) : ℤ := (five.map fun i => if g = i then (1:ℤ) else 0).sum

def evalFive (u : IntegralP) : ℤ := (five.map fun i => u.coeff i).sum

noncomputable def zSum (s : List P) (w : P → ℤ) : IntegralP :=
  (s.map fun i => MonoidAlgebra.single i (w i)).sum

theorem fiveSingle (g : P) (n : ℤ) :
    evalFive (MonoidAlgebra.single g n) = hitFive g * n := by
  simp [evalFive, hitFive, five, Finsupp.single_apply, add_mul, ite_mul]

theorem fiveZero : evalFive 0 = 0 := rfl

theorem fiveAdd (u v : IntegralP) : evalFive (u+v) = evalFive u + evalFive v := by
  simp [evalFive, five]
  abel

theorem fiveTwo (u : IntegralP) : evalFive (2*u) = 2 * evalFive u := by
  rw [two_mul, fiveAdd, two_mul]

theorem fiveFour (u : IntegralP) : evalFive (4*u) = 4 * evalFive u := by
  rw [show (4 : IntegralP) = 2*2 by norm_num, mul_assoc, fiveTwo, fiveTwo]
  ring

theorem zSumCons (i : P) (s : List P) (w : P → ℤ) :
    zSum (i::s) w = MonoidAlgebra.single i (w i) + zSum s w := rfl

def rowFive (s : List P) (i : P) : ℤ := (s.map fun j => hitFive (i*j)).sum

def colFive (s : List P) (j : P) : ℤ := (s.map fun i => hitFive (i*j)).sum

theorem fiveRow (s : List P) (i : P) (n : ℤ) :
    evalFive (MonoidAlgebra.single i n * zSum s 1) = rowFive s i * n := by
  induction s with
  | nil => rw [show zSum [] 1 = 0 by rfl, mul_zero, fiveZero]; simp [rowFive]
  | cons j s ih =>
    rw [zSumCons, mul_add, fiveAdd, MonoidAlgebra.single_mul_single, fiveSingle, ih]
    change hitFive (i*j) * (n*1) + rowFive s i * n = (hitFive (i*j) + rowFive s i)*n
    rw [mul_one, add_mul]

theorem fiveCol (s : List P) (j : P) (n : ℤ) :
    evalFive (zSum s 1 * MonoidAlgebra.single j n) = colFive s j * n := by
  induction s with
  | nil => rw [show zSum [] 1 = 0 by rfl, zero_mul, fiveZero]; simp [colFive]
  | cons i s ih =>
    rw [zSumCons, add_mul, fiveAdd, MonoidAlgebra.single_mul_single, fiveSingle, ih]
    change hitFive (i*j) * (1*n) + colFive s j * n = (hitFive (i*j) + colFive s j)*n
    rw [one_mul, add_mul]

theorem fiveLeft (s t : List P) (w : P → ℤ) :
    evalFive (zSum s w * zSum t 1) = (s.map fun i => rowFive t i * w i).sum := by
  induction s with
  | nil => rw [show zSum [] w = 0 by rfl, zero_mul, fiveZero]; rfl
  | cons i s ih => rw [zSumCons, add_mul, fiveAdd, fiveRow, ih]; rfl

theorem fiveRight (s t : List P) (w : P → ℤ) :
    evalFive (zSum s 1 * zSum t w) = (t.map fun j => colFive s j * w j).sum := by
  induction t with
  | nil => rw [show zSum [] w = 0 by rfl, mul_zero, fiveZero]; rfl
  | cons j t ih => rw [zSumCons, mul_add, fiveAdd, fiveCol, ih]; rfl

theorem sumEvenFive (s : List P) (f w : P → ℤ) (h : (s.map f).all (fun t => decide (2 ∣ t)) = true) :
    2 ∣ (s.map fun i => f i * w i).sum := by
  induction s with
  | nil => exact dvd_zero _
  | cons i s ih =>
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    exact dvd_add (dvd_mul_of_dvd_left h.1 _) (ih h.2)

end KaplanskyCharZeroAndTorsionFreeGroupRings
