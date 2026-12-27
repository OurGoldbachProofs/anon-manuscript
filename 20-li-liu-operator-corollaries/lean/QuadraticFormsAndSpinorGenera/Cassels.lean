import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Diagonal forms, anisotropy and clearing denominators. -/

namespace QuadraticFormsAndSpinorGenera
namespace Cassels

open Polynomial
open scoped nonZeroDivisors

variable {ι : Type*} [Fintype ι] {R S : Type*} [CommRing R] [CommRing S]

def diag (a x : ι → R) : R := ∑ i, a i * (x i)^2

def pair (a x y : ι → R) : R := ∑ i, a i * x i * y i

def Anis (a : ι → R) : Prop := ∀ x, diag a x = 0 → x = 0

theorem map_diag (e : R →+* S) (a x : ι → R) :
    e (diag a x) = diag (e ∘ a) (e ∘ x) := by
  simp only [diag, Function.comp_apply, map_sum, map_mul, map_pow]

theorem map_pair (e : R →+* S) (a x y : ι → R) :
    e (pair a x y) = pair (e ∘ a) (e ∘ x) (e ∘ y) := by
  simp only [pair, Function.comp_apply, map_sum, map_mul]

theorem expand (a x y : ι → R) (c d : R) :
    diag a (fun i => c * x i + d * y i) =
      c^2 * diag a x + 2 * c * d * pair a x y + d^2 * diag a y := by
  unfold diag pair
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem scale (a x : ι → R) (c : R) :
    diag a (fun i => c * x i) = c^2 * diag a x := by
  unfold diag
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem pair_comm (a x y : ι → R) : pair a x y = pair a y x := by
  unfold pair
  exact Finset.sum_congr rfl fun i _ => by ring

theorem pair_self (a x : ι → R) : pair a x x = diag a x := by
  simp only [pair, diag, sq, mul_assoc]

theorem pair_linear (a u x y : ι → R) (c d : R) :
    pair a u (fun i => c * x i + d * y i) = c * pair a u x + d * pair a u y := by
  unfold pair
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end Cassels
end QuadraticFormsAndSpinorGenera
