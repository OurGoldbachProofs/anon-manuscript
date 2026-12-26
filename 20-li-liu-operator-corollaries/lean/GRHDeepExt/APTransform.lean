module

public import GRHDeep.PrimeVariance
public import GRHPillars.ArParseval

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeepExt
noncomputable section
open GRHPillars GRHDeep Finset ArithmeticFunction Chebyshev
open scoped Classical

/-- The reduced representatives, including 0 when q = 1. -/
def reduced (q : ℕ) := (range q).filter (fun a => a.Coprime q)

theorem card_reduced (q : ℕ) : (reduced q).card = q.totient := by
  rw [reduced,Nat.totient_eq_card_coprime]
  congr 1
  ext a
  rw [mem_filter, mem_filter, Nat.coprime_comm]

namespace Progression

/-- The switch removes exactly the terms at proper prime powers. -/
def weight (primes : Bool) (n : ℕ) : ℝ :=
  if primes = true ∧ ¬ n.Prime then 0 else vonMangoldt n

def mass (primes : Bool) (q : ℕ) (a : ZMod q) (x : ℝ) : ℝ :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊, if (n : ZMod q) = a then weight primes n else 0

lemma mass_mono (b : Bool) (q : ℕ) (a : ZMod q) : Monotone (mass b q a) := by
  intro x y h
  refine sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc le_rfl (Nat.floor_mono h))
    (fun n _ _ => ?_)
  unfold weight
  split_ifs <;> first | exact le_rfl | exact vonMangoldt_nonneg

lemma increment {α : Type*} [AddCommGroup α] {x y : ℝ} (h : x ≤ y) (f : ℕ → α) :
    (∑ n ∈ Ioc 0 ⌊y⌋₊, f n) - ∑ n ∈ Ioc 0 ⌊x⌋₊, f n =
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, f n := by
  rw [← sum_sdiff_eq_sub (Ioc_subset_Ioc le_rfl (Nat.floor_mono h))]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext n
  simp only [mem_sdiff,mem_Ioc]
  omega

variable {q : ℕ} [NeZero q]

def coeff (b : Bool) (χ : DirichletCharacter ℂ q) (x h : ℝ) : ℂ :=
  (∑ n ∈ Ioc ⌊x⌋₊ ⌊x+h⌋₊, χ n * (weight b n : ℂ)) -
    (if χ = 1 then 1 else 0) * (h : ℂ)

/-- Exact Parseval identity for real windows. The centre uses h, with no rounding. -/
theorem parseval (b : Bool) (q : ℕ) [NeZero q] (x h : ℝ) (hh : 0 ≤ h) :
    (q.totient : ℝ) * (∑ a ∈ reduced q,
      (mass b q a (x+h) - mass b q a x - h / q.totient)^2) =
      ∑ χ : DirichletCharacter ℂ q, ‖coeff b χ x h‖^2 := by
  let f (z : ZMod q) : ℂ := if IsUnit z then
    ((mass b q z (x+h) - mass b q z x - h / q.totient : ℝ) : ℂ) else 0
  have hs (z : ZMod q) (hz : f z ≠ 0) : IsUnit z := by
    by_contra hn
    exact hz (by simp [f, hn])
  have hf (χ : DirichletCharacter ℂ q) :
      (∑ z, f z * χ z) = coeff b χ x h := by
    let w (n : ℕ) (z : ZMod q) : ℂ := if (n : ZMod q) = z then weight b n else 0
    have he (z : ZMod q) : f z * χ z =
        (∑ n ∈ Ioc ⌊x⌋₊ ⌊x+h⌋₊, w n z * χ z) -
          (h:ℂ) / q.totient * (if IsUnit z then χ z else 0) := by
      by_cases hz : IsUnit z
      · rw [← sum_mul, show f z = _ from ite_eq_left hz]
        simp only [mass, increment (show x ≤ x+h by linarith), Complex.ofReal_sub,
          Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_sum, apply_ite Complex.ofReal,
          Complex.ofReal_zero, sub_mul, w, hz, ↓reduceIte]
      · simp [hz, χ.map_nonunit hz]
    simp_rw [he]
    rw [sum_sub_distrib, sum_comm, ← mul_sum, Ar.char_centre, coeff]
    congr 1
    exact sum_congr rfl fun n _ => by simp [w, ite_mul, mul_comm]
  simp_rw [← hf]
  rw [Ar.mul_energy f hs, ← Ar.sum_range_zmod (fun z => ‖f z‖^2)]
  congr 1
  rw [reduced, sum_filter]
  refine sum_congr rfl fun a _ => ?_
  unfold f
  by_cases ha : a.Coprime q
  · rw [ite_eq_left ha, ite_eq_left ((ZMod.isUnit_iff_coprime a q).mpr ha),
      Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [ite_eq_right ha, ite_eq_right (mt (ZMod.isUnit_iff_coprime a q).mp ha)]
  simp

lemma powers_bound (b : Bool) (χ : DirichletCharacter ℂ q) (x h : ℝ) (hh : 0 ≤ h) :
    ‖coeff b χ x h - coeff false χ x h‖ ≤
      (psi (x+h)-theta (x+h)) - (psi x-theta x) := by
  rw [coeff,coeff,sub_sub_sub_cancel_right,← sum_sub_distrib,
    psi_sub_theta_eq_sum_not_prime,psi_sub_theta_eq_sum_not_prime,
    sum_filter,sum_filter,increment (show x ≤ x+h by linarith)]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  by_cases hp : n.Prime
  · simp [weight,hp]
  cases b
  · simp [weight,hp]
  simp only [weight,hp,not_false_eq_true,and_self,↓reduceIte, Bool.false_eq_true,
    false_and, Complex.ofReal_zero,mul_zero, zero_sub,norm_neg,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
  exact mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)

open Sharp Local

lemma rounding (χ : DirichletCharacter ℂ q) {x h : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) :
    ‖coeff false χ x h - (cumul (charCoeff χ) (x+h) - cumul (charCoeff χ) x)‖ ≤ 1 := by
  have he : Icc 0 ⌊x+h⌋₊ \ Icc 0 ⌊x⌋₊ = Ioc ⌊x⌋₊ ⌊x+h⌋₊ := by
    ext n
    simp only [mem_sdiff,mem_Icc,mem_Ioc]
    omega
  have hle := Nat.floor_mono (show x ≤ x+h by linarith)
  rw [cumul,cumul,← sum_sdiff_eq_sub (Icc_subset_Icc le_rfl hle),he]
  simp only [charCoeff,coeff,weight,Bool.false_eq_true,false_and,↓reduceIte,
    sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.cast_sub hle,
    sub_sub_sub_cancel_left]
  by_cases hc : χ = 1
  · simp only [hc, ↓reduceIte,mul_one,one_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> linarith [Nat.floor_le hx, Nat.floor_le (add_nonneg hx hh),Nat.lt_floor_add_one x,Nat.lt_floor_add_one (x+h)]
  simp [hc]

end Progression

def psiAP (q a : ℕ) : ℝ → ℝ := Progression.mass false q a

def thetaAP (q a : ℕ) : ℝ → ℝ := Progression.mass true q a

end
end GRHDeepExt
