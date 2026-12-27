module
public import Mathlib.Data.Nat.Dist

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmPillaiRadical

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

theorem restore_scale {d M K e c C R L : ℝ} (hd : 1 ≤ d) (hl : d ≤ c)
    (hm : 0 ≤ M) (hk : 0 ≤ K) (he : 0 < e) (hr : 0 ≤ R) (h : R*d ≤ L)
    (abc : C ≤ max M (K*R^(1+e))) :
    C*d ≤ max (M*c) (K*L^(1+e)) := by
  have hp : 0 ≤ d := by linarith
  rcases le_max_iff.mp abc with h1|h2
  · exact le_max_of_le_left (mul_le_mul h1 hl hp hm)
  apply le_max_of_le_right
  calc
    _ ≤ K * R^(1+e) * d := mul_le_mul_of_nonneg_right h2 hp
    _ ≤ K * R^(1+e) * d^(1+e) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.self_le_rpow_of_one_le hd (by linarith)
    _ = K * (R*d)^(1+e) := by rw [Real.mul_rpow hr hp, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h (by linarith)) hk

theorem ordered_powers {a b x y c : ℕ} {M K e : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (eq : c + b^y = a^x)
    (hm : 0 ≤ M) (hk : 0 ≤ K) (he : 0 < e)
    (abc : ∀ A B C, Triple A B C → (C:ℝ) ≤ max M (K*(rad (A*B*C):ℝ)^(1+e))) :
    (a:ℝ)^x ≤ max (M*c) (K*((c:ℝ)*(a*b))^(1+e)) := by
  obtain ⟨d,A,B,C,hd,hl,ht,hC,hr⟩ := primitive_powers ha hb hc eq
  have hh := restore_scale (d := d) (c := c) (L := (c:ℝ)*(a*b))
    (by exact_mod_cast hd) (by exact_mod_cast hl) hm hk he
    (by positivity) (by exact_mod_cast hr) (abc _ _ _ ht)
  rw [← Nat.cast_mul,hC,Nat.cast_pow] at hh
  exact hh

theorem pillai_height {a b x y c : ℕ} {M K e : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (eq : Nat.dist (a^x) (b^y) = c)
    (hm : 0 ≤ M) (hk : 0 ≤ K) (he : 0 < e)
    (abc : ∀ A B C, Triple A B C → (C:ℝ) ≤ max M (K*(rad (A*B*C):ℝ)^(1+e))) :
    max ((a:ℝ)^x) ((b:ℝ)^y) ≤ max (M*c) (K*((c:ℝ)*(a*b))^(1+e)) := by
  rcases le_total (b^y) (a^x) with h|h
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h] at eq
    rw [max_eq_left (by exact_mod_cast h : (b:ℝ)^y ≤ (a:ℝ)^x)]
    exact ordered_powers (y := y) ha hb hc (by omega) hm hk he abc
  · rw [Nat.dist_eq_sub_of_le h] at eq
    rw [max_eq_right (by exact_mod_cast h : (a:ℝ)^x ≤ (b:ℝ)^y), mul_comm (a:ℝ)]
    exact ordered_powers (y := x) hb ha hc (by omega) hm hk he abc

end Iwm
