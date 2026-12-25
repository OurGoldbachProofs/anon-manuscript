import CondensedAnalytic.OperatorIdeals.C4

noncomputable section
namespace CondensedDeep.Limit
open CondensedAnalytic.OperatorIdeals
set_option maxRecDepth 4096

def width (r : ℕ) := (435*r^2)/278 + 2*r + 50
def dim (r : ℕ) := r^2 + width r

lemma size_ratio {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : (1148:ℝ)/713 < x)
    (hk : 100/(x-1148/713) < r) :
    (↑(dim r+width r+32+1):ℝ) < (dim r:ℝ)*x := by
  have hp : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hp' := zero_lt_one.trans_le hp
  have hd := sub_pos.mpr hx
  have hf : 278*width r ≤ 435*r^2+556*r+13900 := by
    unfold width
    omega
  have hf' : 278*(width r:ℝ) ≤ 435*(r:ℝ)^2+556*r+13900 := by exact_mod_cast hf
  have hh : (dim r:ℝ) ≥ (r:ℝ)^2 := by unfold dim; push_cast; exact le_add_of_nonneg_right (by positivity)
  have hm := mul_lt_mul_of_pos_right ((div_lt_iff₀ hd).mp hk) hp'
  have hm' := mul_le_mul_of_nonneg_right hh hd.le
  unfold dim at *
  push_cast at *
  linarith only [hf',hm,hm',hp]

lemma prime_bound {r : ℕ} {x : ℝ} (hx : (↑(dim r+width r+32+1):ℝ) < (dim r:ℝ)*x)
    {C : ℝ} (h : ∀ q : ℕ, Nat.Prime q → 11 ≤ q → 4*r ≤ q → 2*(2*r+1)^8 < q →
      C3.N (q^dim r) ≤ C * (q:ℝ)^(dim r + width r + 32)) :
    ∃ n : ℕ, 2 ≤ n ∧ C3.N n < (n:ℝ)^x := by
  obtain ⟨m,hm⟩ := exists_nat_gt C
  obtain ⟨q,hq,hq'⟩ := Nat.exists_infinite_primes (11+4*r+m+2*(2*r+1)^8)
  have hq1 : 1 < (q:ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq2 : 2 ≤ q^dim r := (show 2 ≤ q by omega).trans
    (Nat.le_self_pow (by unfold dim width; omega) q)
  refine ⟨q^dim r,hq2,?_⟩
  have hC : C < (q:ℝ) := hm.trans_le (by exact_mod_cast (show m ≤ q by omega))
  apply (h q hq' (by omega) (by omega) (by omega)).trans_lt
  rw [Nat.cast_pow,← Real.rpow_natCast_mul (zero_lt_one.trans hq1).le]
  refine lt_trans ?_ (Real.rpow_lt_rpow_of_exponent_lt hq1 hx)
  rw [Real.rpow_natCast,pow_succ,mul_comm C]
  exact mul_lt_mul_of_pos_left hC (by positivity)

theorem exponent_le (h : ∀ r : ℕ, 1 ≤ r → ∃ C : ℝ, ∀ q : ℕ,
    Nat.Prime q → 11 ≤ q → 4*r ≤ q → 2*(2*r+1)^8 < q →
    C3.N (q^dim r) ≤ C * (q:ℝ)^(dim r + width r + 32)) :
    C3.exponent ≤ 1148/713 := by
  have hlo : ∀ y ∈ C3.orders, (3:ℝ)/2 ≤ y := by
    rintro _ ⟨n,hn,rfl⟩
    exact C3.order_lower hn
  apply le_of_forall_gt
  intro x hx
  obtain ⟨r,hr⟩ := exists_nat_gt (100/(x-1148/713))
  have hpos : 0 < (r:ℝ) := lt_trans (div_pos (by norm_num) (sub_pos.mpr hx)) hr
  have hr' : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hpos.ne')
  obtain ⟨C,hC⟩ := h r hr'
  obtain ⟨n,hn,hN⟩ := prime_bound (size_ratio hr' hx hr) hC
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn0 : 0 < C3.N n := lt_of_lt_of_le (by positivity) (C3.pointwise_lower hn)
  have hmem : Real.logb n (C3.N n) ∈ C3.orders := ⟨n,hn,rfl⟩
  exact (csInf_le ⟨_,hlo⟩ hmem).trans_lt ((Real.logb_lt_iff_lt_rpow hn' hn0).mpr hN)

end CondensedDeep.Limit
