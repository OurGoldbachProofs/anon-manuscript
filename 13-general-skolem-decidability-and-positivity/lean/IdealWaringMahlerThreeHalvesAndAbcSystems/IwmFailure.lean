module

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmReduction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

theorem failure_certificate {u v k : ℕ} (hv : 0 < v) (hu : v < u) (h : u.Coprime v)
    (bad : ¬ Good u v k) :
    let d := divisor u v k
    0 < d ∧ ∃ a b c : ℕ, Triple a b c ∧ v^k < c ∧ u^k < c*d ∧
      rad (a*b*c) * d^2 * (v^k)^2 < rad (u*v) * (u^k)^2 := by
  let d := divisor u v k
  obtain ⟨hd,_,a,b,c,ht,ha,hb,hc,hr⟩ := reduce_gap (k := k) (hv.trans hu) hv h
  have ds : d ≤ gap u v k := Nat.le_of_dvd (gap_spec hv).1 (Nat.gcd_dvd_left _ _)
  have hq := lt_of_not_ge (mt (good_iff hv).mpr bad)
  have hvk := pow_pos hv k
  refine ⟨hd,a,b,c,ht,?_,?_,?_⟩
  · apply (Nat.mul_lt_mul_right hd).mp
    rw [hc, mul_comm]
    exact (Nat.mul_lt_mul_right hvk).mpr (by omega)
  · rw [hc, ← (gap_spec hv).2]
    exact Nat.lt_add_of_pos_left (gap_spec hv).1
  · have hh : rad (a*b*c) * d^2 < rad (u*v) * quo u v k ^ 2 :=
      lt_of_le_of_lt hr ((Nat.mul_lt_mul_left (Nat.radical_pos _)).mpr (gap_product hv bad))
    refine lt_of_lt_of_le ((Nat.mul_lt_mul_right (pow_pos hvk 2)).mpr hh) ?_
    rw [mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.div_mul_le_self _ _) _)

end Iwm
