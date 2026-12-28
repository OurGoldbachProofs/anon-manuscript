module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseRosati

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese

variable {k n a b c d e f : ℕ}

/-- Salez (14a). -/
theorem linearA (hn : 0 < n) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : k*b*c*d-1 ∣ b+n*c) : Sol k n := by
  obtain ⟨a,ha⟩ := h
  have pos : 0 < (k*b*c*d-1)*a := by rw [← ha]; positivity
  have ha' := positiveFactor pos
  have h1 := positiveFactor ((Nat.mul_comm _ _ ▸ pos) : 0 < a*(k*b*c*d-1))
  refine typeTwo hn ha' hb hc hd ?_
  nlinarith only [ha, congrArg (fun u => u*a) (show k*b*c*d-1+1 = k*b*c*d by omega)]

/-- Salez (14c). The sign of the reconstructed factor follows from n+e > 0. -/
theorem linearC (hn : 0 < n) (hb : 0 < b) (hd : 0 < d)
    (h : k*b*d*e ∣ n+e+k*b*b*d) : Sol k n := by
  obtain ⟨c,hc⟩ := h
  have cp := positiveFactor (show 0 < k*b*d*e*c by rw [← hc]; positivity)
  have l : b < e*c := by
    by_contra! hle
    nlinarith only [hc,hn,Nat.mul_le_mul_left (k*b*d) hle]
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le l.le
  refine typeTwo hn (show 0 < a by omega) hb cp hd ?_
  have t : k*a*b*d = n+e := by nlinarith only [hc,congrArg (fun u => k*b*d*u) ha]
  nlinarith only [congrArg (fun u => u*c) t,ha]

/-- Reconstruction from the pair of equations in (15b) and (15d). -/
theorem pairI (hn : 0 < n) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (u : n+f = k*b*c*d) (v : f ∣ n*b+c) : Sol k n := by
  obtain ⟨a,h⟩ := v
  have ha := positiveFactor (show 0 < f*a by rw [← h]; positivity)
  refine typeOne hn ha hb hc hd ?_
  nlinarith only [congrArg (fun t => a*t) u,h]

theorem linearB (hn : 0 < n) (hb : 0 < b) (hc : 0 < c)
    (h : k*b*c ∣ n+f) (g : f ∣ n*b+c) : Sol k n := by
  obtain ⟨d,u⟩ := h
  exact pairI hn hb hc (positiveFactor (show 0 < k*b*c*d by rw [← u]; positivity)) u g

end Ese
