module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseLinear

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese

variable {k n b c d f : ℕ}

theorem divisorI (hn : 0 < n) (hb : 0 < b) (hd : 0 < d)
    (h : k*b*d ∣ n+f) (g : f ∣ k*b*b*d+1) : Sol k n := by
  obtain ⟨c,u⟩ := h
  have hc := positiveFactor (show 0 < k*b*d*c by rw [← u]; positivity)
  refine pairI hn hb hc hd (f:=f) (by nlinarith only [u]) ?_
  apply (Nat.dvd_add_iff_left (dvd_mul_right f b)).mpr
  rw [show n*b+c+f*b = (k*b*b*d+1)*c by nlinarith only [congrArg (fun t => t*b) u]]
  exact dvd_mul_of_dvd_left g _

theorem quadraticI (hn : 0 < n) (hc : 0 < c) (hd : 0 < d)
    (cop : f.Coprime (k*c*d)) (h : k*c*d ∣ n+f) (g : f ∣ n^2+k*c*c*d) :
    Sol k n := by
  obtain ⟨b,u⟩ := h
  have hb := positiveFactor (show 0 < k*c*d*b by rw [← u]; positivity)
  refine pairI hn hb hc hd (f:=f) (by nlinarith only [u]) ?_
  apply cop.dvd_of_dvd_mul_left
  rw [show k*c*d*(n*b+c) = n^2+k*c*c*d+f*n by nlinarith only [congrArg (fun t => t*n) u]]
  exact dvd_add g (dvd_mul_right f n)

end Ese
