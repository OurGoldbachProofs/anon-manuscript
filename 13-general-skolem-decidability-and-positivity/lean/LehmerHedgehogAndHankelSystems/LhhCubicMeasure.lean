module
public import LehmerHedgehogAndHankelSystems.LhhCubic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace LehmerHedgehogAndHankelSystems

open Polynomial

lemma aux_divisibility {P : ℤ[X]} (hm : P.Monic) {T B : ℤ[X]} {D : ℕ}
    (he : ∀ z : ℂ, aeval z P = 0 → aeval z T = (D : ℂ) * aeval z B) :
    (D : ℤ)^P.natDegree ∣ P.resultant T := by
  refine ⟨P.resultant B, ?_⟩
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, res_product hm, res_product hm]
  have e : ((P.aroots ℂ).map fun z => aeval z T) =
      ((P.aroots ℂ).map fun z => (D : ℂ) * aeval z B) :=
    Multiset.map_congr rfl (fun z hz => he z (mem_aroots.mp hz).2)
  rw [e, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
      aroots_card hm]

lemma aux_nonvanishing {P R : ℤ[X]} {m : ℕ} (hm : P.Monic)
    (he : P = (X^m+1)^3 + 9*R)
    (hn : ∀ z : ℂ, aeval z P = 0 → z^m+1 ≠ 0)
    (z : ℂ) (hz : aeval z P = 0) : aeval z (cubeAux m) ≠ 0 := by
  have hr := eval_integral (z := z) ⟨P,hm,hz⟩ R
  have he' : (z^m+1)^3 + 9*aeval z R = 0 := by
    rw [he] at hz
    simpa only [_root_.map_add, _root_.map_pow, map_one, _root_.map_mul, map_ofNat,
      aeval_X] using hz
  obtain ⟨hu,hv⟩ := cubic_nonvanishing hr he' (hn z hz)
  rw [cube_aux_value, envelope]
  exact pow_ne_zero _ (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hn z hz)) hu) (pow_ne_zero _ hv))

/-- A uniform bound for the cubic congruence stratum, including reducible inputs. -/
theorem cubic_power_gap {P R : ℤ[X]} {m : ℕ} (hm : 0 < m) (hr : R.natDegree < m*3)
    (he : P = (X^m+1)^3 + 9*R) (hn : ∀ z : ℂ, aeval z P = 0 → z^m+1 ≠ 0) :
    3^106 ≤ 1200000^3 * measure P ^ 64 := by
  have hmon : P.Monic ∧ P.natDegree = m*3 := by
    have h := family_degree hm hr
    rw [he]
    norm_num at h
    exact h
  obtain ⟨B,hb⟩ := cube_aux_lift he
  have hd : (((3^106)^P.natDegree : ℕ) : ℤ) ∣ P.resultant (cubeAux m) := by
    rw [Nat.cast_pow]
    apply aux_divisibility (B := B) hmon.1
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hb
  have e := (res_lower hmon.1 (aux_nonvanishing hmon.1 he hn) _ hd).trans
    (res_upper hmon.1 (fun z _ => cube_aux_bound m z))
  have hp : 0 < P.natDegree := by rw [hmon.2]; positivity
  have hnn : 0 ≤ measure P := mapMahlerMeasure_nonneg _ _
  apply le_of_pow_le_pow_left₀ hp.ne' (by positivity)
  rw [mul_pow, ← pow_mul (measure P), show 64 * P.natDegree = m * 192 by rw [hmon.2]; omega]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using e

theorem cubic_uniform {P R : ℤ[X]} {m : ℕ} (hm : 0 < m) (hr : R.natDegree < m*3)
    (he : P = (X^m+1)^3 + 9*R) (hn : ∀ z : ℂ, aeval z P = 0 → z^m+1 ≠ 0) :
    16/5 < measure P := by
  have hnn : 0 ≤ measure P := mapMahlerMeasure_nonneg _ _
  apply lt_of_pow_lt_pow_left₀ 64 hnn
  apply lt_of_mul_lt_mul_left _ (show (0 : ℝ) ≤ 1200000^3 by norm_num)
  exact lt_of_lt_of_le (by norm_num) (cubic_power_gap hm hr he hn)

def cubicExample (m : ℕ) : ℤ[X] := (X^m+1)^3 + 9*(X+X^(m*3-1))

lemma cubic_example_nocollision {m : ℕ} (hm : 0 < m) (hv : Even m)
    (z : ℂ) (hz : aeval z (cubicExample m) = 0) : z^m+1 ≠ 0 := by
  intro he
  simp only [cubicExample, _root_.map_add, _root_.map_pow, _root_.map_mul, aeval_X,
    map_one, map_ofNat, he] at hz
  have hr : z + z^(m*3-1) = 0 := by linear_combination hz / 9
  have h3 : z^(m*3-1) * z = -1 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega), pow_mul, eq_neg_of_add_eq_zero_left he]
    norm_num
  have h2 : z^2 = 1 := by linear_combination z*hr - h3
  obtain ⟨k,rfl⟩ := hv
  rw [← two_mul, pow_mul, h2, one_pow] at he
  norm_num at he

theorem cubic_examples {m : ℕ} (hm : 0 < m) (hv : Even m) :
    (cubicExample m).Monic ∧ (cubicExample m).natDegree = m*3 ∧
    16/5 < measure (cubicExample m) := by
  have hr : (X+X^(m*3-1) : ℤ[X]).natDegree < m*3 := by
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    rw [natDegree_X, natDegree_X_pow]
    omega
  have h := family_degree hm hr
  norm_num at h
  exact ⟨h.1,h.2,cubic_uniform hm hr rfl (cubic_example_nocollision hm hv)⟩

#print axioms aux_divisibility
#print axioms aux_nonvanishing
#print axioms cubic_power_gap
#print axioms cubic_uniform
#print axioms cubic_example_nocollision
#print axioms cubic_examples

end LehmerHedgehogAndHankelSystems

