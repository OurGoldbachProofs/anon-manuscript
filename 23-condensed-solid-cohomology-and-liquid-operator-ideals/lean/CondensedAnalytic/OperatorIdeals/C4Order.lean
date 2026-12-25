import CondensedAnalytic.OperatorIdeals.C3Result

/-! Size absorption in the nine-dimensional construction. -/
noncomputable section
namespace CondensedAnalytic.OperatorIdeals.Further
open Module

theorem standard9 (p : ℕ) [Fact p.Prime] :
    ∃ B : LinearMap.BilinForm (ZMod p) (Fin 9 → ZMod p), B.IsSymm ∧ B.Nondegenerate := by
  refine ⟨dotProductBilin (ZMod p) (ZMod p),?_,?_,?_⟩
  · exact ⟨fun x y => dotProduct_comm x y⟩
  · intro x hx
    ext i
    have ht : x ⬝ᵥ Pi.single i (1:ZMod p) = 0 := hx _
    simpa using ht
  intro y hy
  ext i
  have ht : Pi.single i (1:ZMod p) ⬝ᵥ y = 0 := hy _
  simpa using ht

def fee (L : ℕ) : ℝ := 461118+3024*(L:ℝ)

lemma fit {p k : ℕ} (hp : 11 ≤ p) (hk : p ≤ 2^k) :
    p^36 * 3^64 < 2^(36*k+103) ∧ fee (36*k+103) ≤ 1000000*(k:ℝ) := by
  constructor
  · rw [pow_add,mul_comm 36 k,pow_mul]
    apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk 36)).trans_lt
    exact Nat.mul_lt_mul_of_pos_left (by decide : 3^64 < 2^103) (by positivity)
  have ht : 1 ≤ (k:ℝ) := by
    apply Nat.one_le_cast.mpr
    by_contra! h
    rw [show k = 0 by omega,pow_zero] at hk
    omega
  unfold fee
  push_cast
  linarith only [ht]

lemma prime_size {r : ℝ} (hr : (29:ℝ)/18 < r) :
    ∃ p k : ℕ, p.Prime ∧ 11 ≤ p ∧ p ≤ 2^k ∧
      1000000*(k:ℝ)*(p:ℝ)^29 < ((p:ℝ)^18)^r := by
  let a := (18*r-29)/2
  have ha : 0 < a := by unfold a; linarith only [hr]
  obtain ⟨p,hp,h₁,he⟩ := C3.prime_above_power ha (by positivity : 0 < 2000000*(a⁻¹+1))
  have h₂ : 1 ≤ (p:ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have h₃ := zero_lt_one.trans_le h₂
  have hh := Real.log_le_sub_one_of_pos (by positivity : 0 < (p:ℝ)^a)
  rw [Real.log_rpow h₃] at hh
  have hl : Real.log p ≤ a⁻¹ * (p:ℝ)^a := by
    rw [le_inv_mul_iff₀ ha]
    linarith only [hh]
  have hbits : (C3.bits p:ℝ) ≤ (a⁻¹+1)*(p:ℝ)^a := by
    unfold C3.bits
    push_cast
    linarith only [hl,Real.one_le_rpow h₂ ha.le,Nat.floor_le (Real.log_nonneg h₂)]
  have hq : p ≤ 2^(2*C3.bits p) := by
    rw [pow_mul]
    exact (C3.bits_large (by omega : 0 < p)).le
  have hb : 1000000*((↑(2*C3.bits p : ℕ)):ℝ) < (p:ℝ)^a * (p:ℝ)^a := by
    push_cast
    linarith only [hbits,mul_lt_mul_of_pos_right he (by positivity : 0 < (p:ℝ)^a)]
  refine ⟨p,_,hp,h₁,hq,?_⟩
  apply (mul_lt_mul_of_pos_right hb (by positivity : 0 < (p:ℝ)^29)).trans_eq
  rw [← Real.rpow_add h₃,← Real.rpow_natCast _ 29,← Real.rpow_add h₃,
    ← Real.rpow_natCast_mul h₃.le]
  congr 1
  unfold a
  push_cast
  ring

end CondensedAnalytic.OperatorIdeals.Further
