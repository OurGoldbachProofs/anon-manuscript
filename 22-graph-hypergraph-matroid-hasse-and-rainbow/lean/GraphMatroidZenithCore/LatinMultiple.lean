import GraphMatroidZenithCore.LatinClosed

/-! Pair every two determinant factors. The possible leftover determinant
is the only unpaired factor without an extra power in the ordinary estimate. -/

noncomputable section
namespace GraphMatroidZenith
open Finset MvPolynomial

variable {p k m : ℕ} [Fact p.Prime]
local notation "I" => LatinIndex p k m

theorem latinMixed_bound (hp : 5 ≤ p) (hk : k < p) (hk' : 2 ≤ k)
    (hm : m < p) (hm' : 0 < m) (hm₁ : m = 1 → 3 ≤ k)
    {j : ℕ} (hj : j ≤ k) :
    (p : ℤ)^(3*k+k/2) ∣ (latinDPoly p I ^ j * latinEPoly p I ^ (k-j) *
      (latinX I ℤ).det ^ m).coeff (latinJ I) := by
  let i : Fin m := ⟨0,hm'⟩
  let a := (Sum.inr i : I)
  let q := (k-2)*p+m
  have hc : Fintype.card I = 2*p+q := by
    rw [latinIndex_card]
    unfold q
    rw [← add_assoc,← add_mul, Nat.add_sub_cancel' hk']
  let L := latinPairExpansion i hp (k := k) (by omega) hm hc
  let M := latinDetExpansion a hp hm hm'
  let N := latinErrorExpansion a hp
  let W := ((L.pow (j/2)).mul (M.pow (j%2))).mul (N.pow (k-j))
  have h := W.closed_bound hp hk hk' hm hm' hm₁ (by omega) (by omega)
  rw [← pow_mul,← pow_add,Nat.div_add_mod] at h
  exact h

theorem latinMultiple (hp : 5 ≤ p) (hk : k < p) (hk' : 2 ≤ k)
    (hm : m < p) (hm' : 0 < m) (hm₁ : m = 1 → 3 ≤ k) :
    (p : ℤ)^(3*k+k/2) ∣ (Fintype.card I : ℤ)^k *
      latinPower ℤ (k*p+m) (latinJ I) := by
  let f := ((p-1).factorial : ℤ)^Fintype.card I
  let n := (Fintype.card I : ℤ)
  let X := (latinX I ℤ).det
  have he : (C n * X ^ p) = C f * latinDPoly p I + latinEPoly p I := by
    unfold latinEPoly
    exact (add_sub_cancel _ _).symm
  have hc : (Fintype.card I : ℤ)^k * latinPower ℤ (k*p+m) (latinJ I) =
      ((C n * X ^ p)^k * X ^ m).coeff (latinJ I) := by
    rw [mul_pow,← map_pow,← pow_mul,mul_assoc,← pow_add,mul_comm p k,coeff_C_mul]
    rfl
  rw [hc,he,add_pow,Finset.sum_mul,coeff_sum]
  apply dvd_sum
  intro j hj
  have hu := latinMixed_bound hp hk hk' hm hm' hm₁ (Nat.le_of_lt_succ (mem_range.mp hj))
  have ht : (C f * latinDPoly p I)^j * latinEPoly p I^(k-j) * (k.choose j : LatinVars I ℤ) * X^m =
      C (f^j * (k.choose j : ℤ)) * (latinDPoly p I^j * latinEPoly p I^(k-j) * X^m) := by
    rw [mul_pow,← map_pow,map_mul,C_eq_natCast (k.choose j)]
    ring
  rw [ht,coeff_C_mul]
  exact dvd_mul_of_dvd_right hu _

end GraphMatroidZenith
