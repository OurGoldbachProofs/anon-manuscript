module

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmDivision
public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmRadical

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

def divisor (u v k : ℕ) := Nat.gcd (gap u v k) (u ^ k)

theorem reduce_gap {u v k : ℕ} (hu : 0 < u) (hv : 0 < v) (h : u.Coprime v) :
    let d := divisor u v k
    0 < d ∧ d ∣ quo u v k + 1 ∧
    ∃ a b c : ℕ, Triple a b c ∧ a*d = gap u v k ∧ b*d = u^k ∧
      c*d = (quo u v k + 1) * v^k ∧
      rad (a*b*c) * d^2 ≤ rad (u*v) * (gap u v k * (quo u v k+1)) := by
  let s := gap u v k
  let d := divisor u v k
  let t := quo u v k + 1
  obtain ⟨h1,hs⟩ := gap_spec (u := u) (k := k) hv
  obtain ⟨hd,dw,_,ht⟩ := primitive h1 (pow_pos hu k) hs
  have du : d ∣ s := Nat.gcd_dvd_left _ _
  have dv : d ∣ u^k := Nat.gcd_dvd_right _ _
  have dc : d.Coprime (v^k) := Nat.Coprime.of_dvd_left dv (h.pow k k)
  have dt : d ∣ t := dc.dvd_of_dvd_mul_right dw
  change d ∣ t * v^k at dw
  change 0 < d at hd
  have eq : t * v^k / d = (t/d)*v^k := by
    apply Nat.eq_of_mul_eq_mul_left hd
    rw [Nat.mul_div_cancel' dw, ← mul_assoc, Nat.mul_div_cancel' dt]
  refine ⟨hd,dt,s/d,u^k/d,t*v^k/d,ht,Nat.div_mul_cancel du,Nat.div_mul_cancel dv,
    Nat.div_mul_cancel dw,?_⟩
  have hr := radical_quotient hu hv ht.1
    (Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) dt) hd) (Nat.div_dvd_of_dvd dv) eq
  refine (Nat.mul_le_mul_right (d^2) hr).trans ?_
  change rad (u*v)*(s/d*(t/d))*d^2 ≤ rad (u*v)*(s*t)
  rw [show rad (u*v)*(s/d*(t/d))*d^2 = rad (u*v)*(s/d*d*(t/d*d)) by ring,
    Nat.div_mul_cancel du, Nat.div_mul_cancel dt]

end Iwm
