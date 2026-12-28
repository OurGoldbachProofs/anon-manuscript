import ZariskiCancellationCharZeroDimThree.ZczCylinder
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Danielewski

variable {R : Type}

def relation (k : Type) [CommRing k] (n : ℕ) : MvPolynomial (Fin 3) k :=
  MvPolynomial.X 0 ^ n * MvPolynomial.X 1 - (MvPolynomial.X 2 ^ 2 - 1)

abbrev Surface (k : Type) [CommRing k] (n : ℕ) := Charts.Hyp (relation k n)
abbrev A₁ (k : Type) [CommRing k] := Surface k 1
abbrev A₂ (k : Type) [CommRing k] := Surface k 2

def xyz (x y z : R) (i : Fin 3) := if i = 0 then x else if i = 1 then y else z

theorem xyz_zero (x y z : R) : xyz x y z 0 = x := rfl
theorem xyz_one (x y z : R) : xyz x y z 1 = y := rfl
theorem xyz_two (x y z : R) : xyz x y z 2 = z := rfl

variable {k : Type} [CommRing k] [CommRing R] [Algebra k R]

theorem relation_iff (v : Fin 3 → R) (n : ℕ) :
    MvPolynomial.aeval v (relation k n) = 0 ↔ v 0 ^ n * v 1 = v 2 ^ 2 - 1 := by
  simp only [relation, map_sub, map_mul, map_pow, map_one, MvPolynomial.aeval_X, sub_eq_zero]

theorem coord_eq (k : Type) [CommRing k] (n : ℕ) :
    let v := Charts.coord (relation k n)
    v 0 ^ n * v 1 = v 2 ^ 2 - 1 :=
  (relation_iff (k := k) (Charts.coord (relation k n)) n).mp (Charts.vanishes (relation k n))

theorem base_eq (k : Type) [CommRing k] (n : ℕ) :
    let v := Charts.base (relation k n)
    v 0 ^ n * v 1 = v 2 ^ 2 - 1 :=
  (relation_iff (k := k) (Charts.base (relation k n)) n).mp (Charts.base_zero (relation k n))

theorem atPoint_eq {n : ℕ} (f : Surface k n →ₐ[k] R) :
    let v := Charts.coord (relation k n)
    f (v 0) ^ n * f (v 1) = f (v 2) ^ 2 - 1 := by
  simpa only [map_sub, map_one, map_mul, map_pow] using congrArg f (coord_eq k n)

theorem extSurface {n : ℕ} {f g : Surface k n →ₐ[k] R}
    (hx : f (Charts.coord (relation k n) 0) = g (Charts.coord (relation k n) 0))
    (hy : f (Charts.coord (relation k n) 1) = g (Charts.coord (relation k n) 1))
    (hz : f (Charts.coord (relation k n) 2) = g (Charts.coord (relation k n) 2)) :
    f = g := by
  apply Charts.extHyp
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

end ZariskiCancellationCharZeroDimThree.Danielewski
