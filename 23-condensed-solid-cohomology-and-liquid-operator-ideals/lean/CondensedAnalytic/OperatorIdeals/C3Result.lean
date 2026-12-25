import CondensedAnalytic.OperatorIdeals.C3Geometry
import CondensedAnalytic.OperatorIdeals.C3Operator
import CondensedAnalytic.OperatorIdeals.C3Draw
import CondensedAnalytic.OperatorIdeals.C3GeoSizes

/-! The exponent of the identity on real ℓ¹ has infimum strictly below
the golden ratio. The upper estimate uses finite exact decompositions. -/
noncomputable section
namespace CondensedAnalytic.OperatorIdeals.C3
open Module

theorem finite_upper {p L : ℕ} [Fact p.Prime] (hp : 11 ≤ p)
    (hl : p^26 * 3^64 < 2^L) :
    HalfCost (eye (ι := Geometry.Parameter p)) ((576+756*(L:ℝ))*(p:ℝ)^21) := by
  obtain ⟨B,hs,hb⟩ := standard p
  have hd : finrank (ZMod p) (Fin 7 → ZMod p) = 7 := by rw [finrank_pi,Fintype.card_fin]
  obtain ⟨R,hR⟩ := choose_lines B
  obtain ⟨A,S,hA,hS,he⟩ := Geometry.draw hp hs hb hd R hR.valid hR.unique
  have hn : Fintype.card (Geometry.Parameter p) = p^13 := by simp [Geometry.Parameter,ZMod.card]
  exact from_geometry (by omega) hn hl hs hb hd hR A hA S hS he

theorem prime_upper {p L : ℕ} [Fact p.Prime] (hp : 11 ≤ p)
    (hl : p^26 * 3^64 < 2^L) :
    N (p^13) ≤ (576+756*(L:ℝ))*(p:ℝ)^21 :=
  N_upper (by simp [Geometry.Parameter,ZMod.card]) (finite_upper hp hl)

theorem binary_upper {p k : ℕ} [Fact p.Prime] (hp : 11 ≤ p) (hk : p ≤ 2^k) :
    N (p^13) ≤ 100000*(k:ℝ)*(p:ℝ)^21 := by
  have hk' : 1 ≤ (k:ℝ) := by
    apply Nat.one_le_cast.mpr
    by_contra! h
    have : k = 0 := by omega
    rw [this,pow_zero] at hk
    omega
  have hL : p^26 * 3^64 < 2^(26*k+103) := by
    rw [pow_add,mul_comm 26 k,pow_mul]
    apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk 26)).trans_lt
    exact Nat.mul_lt_mul_of_pos_left (by decide : 3^64 < 2^103) (by positivity)
  apply (prime_upper hp hL).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  push_cast
  linarith only [hk']

theorem above {r : ℝ} (hr : (21:ℝ)/13 < r) :
    ∃ n : ℕ, 2 ≤ n ∧ N n < (n:ℝ)^r := by
  obtain ⟨p,L,hp,h₁,h₂,h₃⟩ := sizes r hr
  let _ : Fact p.Prime := ⟨hp⟩
  refine ⟨p^13,(show 2 ≤ p by omega).trans (Nat.le_self_pow (by decide) p),?_⟩
  rw [Nat.cast_pow]
  exact (prime_upper h₁ h₂).trans_lt h₃

theorem counterexample : ∃ n : ℕ, 2 ≤ n ∧ N n < (n:ℝ)^((1+Real.sqrt 5)/2) :=
  above golden

theorem pointwise_lower {n : ℕ} (hn : 2 ≤ n) :
    (n:ℝ)^((3:ℝ)/2) ≤ N n := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn'' : 0 < (n:ℝ) := zero_lt_one.trans_le hn'
  apply le_trans _ (N_lower n)
  rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num, Real.rpow_add hn'',Real.rpow_one,← Real.sqrt_eq_rpow]
  apply (le_div_iff₀ (by positivity)).mpr
  have hk : Real.sqrt n ≤ (n:ℝ) := by
    exact (Real.sqrt_le_left hn''.le).mpr (le_self_pow₀ hn' (by decide))
  nlinarith only [mul_le_mul_of_nonneg_left hk hn''.le,
    congrArg (fun z => (n:ℝ)*z) (Real.sq_sqrt hn''.le)]

theorem order_lower {n : ℕ} (hn : 2 ≤ n) : (3:ℝ)/2 ≤ Real.logb n (N n) := by
  have h : 1 < (n:ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hx : 0 < N n := lt_of_lt_of_le (by positivity) (pointwise_lower hn)
  exact (Real.le_logb_iff_rpow_le h hx).mpr (pointwise_lower hn)

theorem new_range :
    (3:ℝ)/2 ≤ exponent ∧ exponent ≤ (21:ℝ)/13 ∧ exponent < (1+Real.sqrt 5)/2 := by
  have hlow : ∀ x ∈ orders, (3:ℝ)/2 ≤ x := by
    rintro _ ⟨n,hn,rfl⟩
    exact order_lower hn
  have hu : exponent ≤ (21:ℝ)/13 := by
    apply le_of_forall_gt
    intro r hr
    obtain ⟨n,hn,h⟩ := above hr
    have hn' : 1 < (n:ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hx : 0 < N n := lt_of_lt_of_le (by positivity) (pointwise_lower hn)
    have hmem : Real.logb n (N n) ∈ orders := ⟨n,hn,rfl⟩
    exact (csInf_le ⟨_,hlow⟩ hmem).trans_lt ((Real.logb_lt_iff_lt_rpow hn' hx).mpr h)
  have hmem : Real.logb 2 (N 2) ∈ orders := ⟨2,show 2 ≤ (2:ℕ) from le_rfl,by norm_num⟩
  exact ⟨le_csInf ⟨_,hmem⟩ hlow,hu,hu.trans_lt golden⟩

end CondensedAnalytic.OperatorIdeals.C3
