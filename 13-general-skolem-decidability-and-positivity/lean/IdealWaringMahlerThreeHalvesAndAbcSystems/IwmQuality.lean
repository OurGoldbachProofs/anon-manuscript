module

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmHeight

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

noncomputable def growth (u v : ℕ) (e : ℝ) := (u:ℝ) / base u v ^ (1+e)

theorem raise_bound {r d R B e : ℝ} {k : ℕ} (hr : 0 < r) (hd : 0 < d)
    (hR : 0 < R) (hB : 0 < B) (he : 0 < e)
    (h : r * d^2 < R * B^k) :
    r^(1+e) * d * d^(1+2*e) < R^(1+e) * (B^(1+e))^k := by
  have hp := Real.rpow_lt_rpow (by positivity) h (show 0 < 1+e by linarith)
  rw [Real.mul_rpow hr.le (by positivity), Real.mul_rpow hR.le (by positivity),
    ← Real.rpow_natCast_mul hd.le, ← Real.rpow_natCast_mul hB.le,
    mul_comm (k:ℝ), Real.rpow_mul_natCast hB.le,
    show (↑(2:ℕ):ℝ)*(1+e) = 1+(1+2*e) by push_cast; ring,
    Real.rpow_add hd, Real.rpow_one, ← mul_assoc] at hp
  exact hp

theorem ratio_bound {r d R B e U c : ℝ} {k : ℕ} (hr : 0 < r) (hd : 0 < d)
    (hR : 0 < R) (hB : 0 < B) (hc : 0 < c) (he : 0 < e)
    (h : r * d^2 < R * B^k) (hu : U^k < c*d) :
    d^(1+2*e) / R^(1+e) * (U / B^(1+e))^k < c / r^(1+e) := by
  have hp := raise_bound hr hd hR hB he h
  rw [div_pow, div_mul_div_comm]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ < d^(1+2*e) * (c*d) * r^(1+e) := by gcongr
    _ = c * (r^(1+e) * d * d^(1+2*e)) := by ring
    _ < _ := mul_lt_mul_of_pos_left hp hc

theorem failure_quality {u v k : ℕ} {e : ℝ} (hv : 0 < v) (hu : v < u)
    (h : u.Coprime v) (bad : ¬ Good u v k) (he : 0 < e) :
    let d := divisor u v k
    1 ≤ (d:ℝ) ∧ ∃ a b c : ℕ, Triple a b c ∧ (v:ℝ)^k < c ∧
      (d:ℝ)^(1+2*e) / (rad (u*v):ℝ)^(1+e) * growth u v e ^ k <
      (c:ℝ) / (rad (a*b*c):ℝ)^(1+e) := by
  obtain ⟨hd,a,b,c,ht,hv',hu',hr⟩ := real_certificate hv hu h bad
  have hd' : 0 < divisor u v k := by exact_mod_cast hd
  refine ⟨by exact_mod_cast hd',a,b,c,ht,hv',?_⟩
  exact ratio_bound (by exact_mod_cast Nat.radical_pos _) hd (by exact_mod_cast Nat.radical_pos _)
    (base_pos hv hu) (by exact_mod_cast ht.2.2.1) he hr hu'

end Iwm
