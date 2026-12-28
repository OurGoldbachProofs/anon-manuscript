module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseProjection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese

variable {k n s t a b c d e : ℕ}

theorem surface_of_split (h : a+b = c*e) (g : k*a*b*d = s*e+t) :
    Surface k s t a b c d := by
  unfold Surface
  rw [h]
  nlinarith only [congrArg (fun u => u*c) g]

theorem rosatiI (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (h : e ∣ a+b) (g : k*a*b ∣ n*e+1) : Sol k n := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := g
  have cp := positiveFactor (show 0 < e*c by rw [← hc]; positivity)
  have dp := positiveFactor (show 0 < k*a*b*d by rw [← hd]; positivity)
  have l := surface_of_split (s:=n) (t:=1) (hc.trans (Nat.mul_comm e c)) hd.symm
  exact typeOne hn ha hb cp dp (by simpa only [Surface,one_mul] using l)

theorem rosatiII (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (h : e ∣ a+b) (g : k*a*b ∣ n+e) : Sol k n := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := g
  have cp := positiveFactor (show 0 < e*c by rw [← hc]; positivity)
  have dp := positiveFactor (show 0 < k*a*b*d by rw [← hd]; positivity)
  have l := surface_of_split (s:=1) (t:=n) (hc.trans (Nat.mul_comm e c))
    (show k*a*b*d = 1*e+n by omega)
  exact typeTwo hn ha hb cp dp (by simpa only [Surface,one_mul] using l)

end Ese
