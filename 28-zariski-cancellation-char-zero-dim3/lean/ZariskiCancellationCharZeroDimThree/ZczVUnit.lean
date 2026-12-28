import ZariskiCancellationCharZeroDimThree.ZczTBase
import ZariskiCancellationCharZeroDimThree.ZczKEquation
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Rees

variable (k : Type) [Field k]

def X₀ : Cubic.Three k := Charts.coord (Cubic.eqn k) 0
def Y₀ : Cubic.Three k := Charts.coord (Cubic.eqn k) 2
def Z₀ : Cubic.Three k := -Charts.coord (Cubic.eqn k) 1
def T₀ : Cubic.Three k := Charts.coord (Cubic.eqn k) 3

theorem rel₀ : X₀ k ^ 2 * Z₀ k = Y₀ k ^ 2 + T₀ k ^ 3 + X₀ k := by
  have h := (Cubic.eval_zero k (R := Cubic.Three k) (Charts.coord (Cubic.eqn k))).mp
    (Charts.vanishes _)
  unfold X₀ Y₀ Z₀ T₀
  linear_combination -h

theorem parameter_inv {S : Type} [CommRing S] [Algebra k S] (u : kˣ) :
    algebraMap k S (u : k) * algebraMap k S (↑(u⁻¹) : k) = 1 := by
  rw [← map_mul, Units.mul_inv, map_one]

theorem atUnit_relation (u : kˣ) :
    (algebraMap k (Cubic.Three k) (↑(u⁻¹) : k) * X₀ k) ^ 2 *
        (algebraMap k (Cubic.Three k) (u : k) ^ 2 * Z₀ k) =
      Y₀ k ^ 2 + T₀ k ^ 3 + algebraMap k (Cubic.Three k) (u : k) *
        (algebraMap k (Cubic.Three k) (↑(u⁻¹) : k) * X₀ k) := by
  let a := algebraMap k (Cubic.Three k) (u : k)
  let b := algebraMap k (Cubic.Three k) (↑(u⁻¹) : k)
  have he : a*b = 1 := parameter_inv k u
  calc
    _ = (a*b)^2 * (X₀ k ^ 2 * Z₀ k) := by change (b*_)^2 * (a^2*_) = _; ring
    _ = _ := by rw [he, one_pow, one_mul, rel₀, ← mul_assoc, parameter_inv, one_mul]

/-- Evaluate on a nonzero fiber after the invertible change of variables. -/
def atUnit (u : kˣ) : R k →ₐ[k] Cubic.Three k :=
  mkR k (S := Cubic.Three k) _ _ _ _ _ (atUnit_relation k u)

@[simp] theorem atUnit_P (u : kˣ) : atUnit k u (P k) = algebraMap k _ (u : k) :=
  mkR_P k _ _ _ _ _ (atUnit_relation k u)

@[simp] theorem atUnit_X (u : kˣ) :
    atUnit k u (X k) = algebraMap k (Cubic.Three k) (↑(u⁻¹) : k) * X₀ k :=
  mkR_X k _ _ _ _ _ (atUnit_relation k u)

@[simp] theorem atUnit_Y (u : kˣ) : atUnit k u (Y k) = Y₀ k :=
  mkR_Y k _ _ _ _ _ (atUnit_relation k u)

@[simp] theorem atUnit_Z (u : kˣ) :
    atUnit k u (Z k) = algebraMap k (Cubic.Three k) (u : k) ^ 2 * Z₀ k :=
  mkR_Z k _ _ _ _ _ (atUnit_relation k u)

@[simp] theorem atUnit_T (u : kˣ) : atUnit k u (T k) = T₀ k :=
  mkR_T k _ _ _ _ _ (atUnit_relation k u)

end ZariskiCancellationCharZeroDimThree.Rees
