import Mathlib

/-! Absorbing the logarithmic factor and fixing a seven-dimensional model. -/
noncomputable section
namespace CondensedAnalytic.OperatorIdeals.C3

theorem standard (p : ℕ) [Fact p.Prime] :
    ∃ B : LinearMap.BilinForm (ZMod p) (Fin 7 → ZMod p), B.IsSymm ∧ B.Nondegenerate := by
  refine ⟨dotProductBilin (ZMod p) (ZMod p),?_,?_,?_⟩
  · exact ⟨fun x y => dotProduct_comm x y⟩
  · intro x hx
    ext i
    have ht : x ⬝ᵥ Pi.single i (1:ZMod p) = 0 := hx _
    simpa using ht
  · intro y hy
    ext i
    have ht : Pi.single i (1:ZMod p) ⬝ᵥ y = 0 := hy _
    simpa using ht

theorem golden : (21:ℝ)/13 < (1+Real.sqrt 5)/2 := by
  have h : (29:ℝ)/13 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  linarith only [h]

def bits (p : ℕ) := ⌊Real.log p⌋₊+1
def threshold (p : ℕ) := 52*bits p+128

lemma bits_large {p : ℕ} (hp : 0 < p) : p < 4^bits p := by
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp
  have h : Real.log p < (bits p:ℝ) * 1 := by
    rw [bits,Nat.cast_succ,mul_one]
    exact Nat.lt_floor_add_one _
  have hg := Real.exp_lt_exp.mpr h
  rw [Real.exp_log hp',Real.exp_nat_mul] at hg
  have he : Real.exp 1 ≤ 4 := Real.exp_one_lt_three.le.trans (by norm_num)
  exact_mod_cast hg.trans_le (pow_le_pow_left₀ (Real.exp_pos _).le he _)

lemma threshold_large {p : ℕ} (hp : 0 < p) : p^26 * 3^64 < 2^threshold p := by
  have h := Nat.pow_lt_pow_left (bits_large hp) (by decide : 26 ≠ 0)
  apply (Nat.mul_lt_mul_of_pos_right h (by positivity : 0 < 3^64)).trans_le
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 3 ≤ 4) 64)).trans_eq
  rw [← pow_mul,← pow_add,show 4 = 2^2 by rfl,← pow_mul]
  congr 1
  unfold threshold
  ring

lemma threshold_cost {p : ℕ} (hp : 1 ≤ p) :
    576 + 756 * (threshold p:ℝ) ≤ 1000000 * (Real.log p + 1) := by
  have h := Real.log_nonneg (Nat.one_le_cast.mpr hp : 1 ≤ (p:ℝ))
  unfold threshold bits
  push_cast
  linarith only [h,Nat.floor_le h]

lemma prime_above_power {a C : ℝ} (ha : 0 < a) (hc : 0 < C) :
    ∃ p : ℕ, p.Prime ∧ 11 ≤ p ∧ C < (p:ℝ)^a := by
  obtain ⟨n,hn⟩ := exists_nat_gt (C^a⁻¹)
  obtain ⟨p,hp,h⟩ := Nat.exists_infinite_primes (max n 11)
  have ht : C^a⁻¹ < (p:ℝ) := hn.trans_le (Nat.cast_le.mpr ((le_max_left _ _).trans hp))
  have he := Real.rpow_lt_rpow (by positivity) ht ha
  rw [Real.rpow_inv_rpow hc.le ha.ne'] at he
  exact ⟨p,h,(le_max_right _ _).trans hp,he⟩

theorem sizes : ∀ r : ℝ, (21:ℝ)/13 < r →
    ∃ p L : ℕ, p.Prime ∧ 11 ≤ p ∧ p^26 * 3^64 < 2^L ∧
      (576+756*(L:ℝ))*(p:ℝ)^21 < ((p:ℝ)^13)^r := by
  intro r hr
  let a := (13*r-21)/2
  have ha : 0 < a := by unfold a; linarith only [hr]
  obtain ⟨p,hp,h₁,he⟩ := prime_above_power ha (by positivity : 0 < 1000000*(a⁻¹+1))
  have h₂ : 1 ≤ (p:ℝ) := Nat.one_le_cast.mpr (by omega)
  have h₃ := zero_lt_one.trans_le h₂
  have hh := Real.log_le_sub_one_of_pos (by positivity : 0 < (p:ℝ)^a)
  rw [Real.log_rpow h₃] at hh
  have hl : Real.log p ≤ a⁻¹ * (p:ℝ)^a := by
    rw [le_inv_mul_iff₀ ha]
    linarith only [hh]
  have hb : 576+756*(threshold p:ℝ) < (p:ℝ)^a * (p:ℝ)^a := by
    apply (threshold_cost (p := p) (by omega)).trans_lt
    apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right he (by positivity : 0 < (p:ℝ)^a))
    rw [mul_assoc (1000000:ℝ),add_mul,one_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add hl (Real.one_le_rpow h₂ ha.le)) (by positivity)
  refine ⟨p,threshold p,hp,h₁,threshold_large (by omega),?_⟩
  apply (mul_lt_mul_of_pos_right hb (by positivity : 0 < (p:ℝ)^21)).trans_eq
  rw [← Real.rpow_add h₃,← Real.rpow_natCast _ 21, ← Real.rpow_add h₃,
    ← Real.rpow_natCast_mul h₃.le]
  congr 1
  unfold a
  push_cast
  ring

end CondensedAnalytic.OperatorIdeals.C3
