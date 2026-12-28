module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese

variable {k n q : ℕ}

theorem Triple.scale {x y z : ℕ} (h : Triple k n x y z) (hq : 0 < q) :
    Triple k (n*q) (x*q) (y*q) (z*q) := by
  obtain ⟨hx,hy,hz,e⟩ := h
  refine ⟨by positivity,by positivity,by positivity,?_⟩
  nlinarith only [congrArg (fun u : ℕ => u*q^3) e]

theorem Sol.scale (h : Sol k n) (hq : 0 < q) : Sol k (n*q) := by
  obtain ⟨x,y,z,t⟩ := h
  exact ⟨_,_,_,t.scale hq⟩

theorem Strict.scale (h : Strict k n) (hq : 0 < q) : Strict k (n*q) := by
  obtain ⟨x,y,z,t,a,b⟩ := h
  exact ⟨_,_,_,t.scale hq,Nat.mul_lt_mul_of_pos_right a hq,Nat.mul_lt_mul_of_pos_right b hq⟩

theorem Sol.lift {m : ℕ} (h : Sol k m) (hn : 0 < n) (d : m ∣ n) : Sol k n := by
  obtain ⟨q,rfl⟩ := d
  exact h.scale (positiveFactor hn)

theorem Strict.lift {m : ℕ} (h : Strict k m) (hn : 0 < n) (d : m ∣ n) : Strict k n := by
  obtain ⟨q,rfl⟩ := d
  exact h.scale (positiveFactor hn)

theorem primeReduction (k : ℕ) :
    (∀ n, 2 ≤ n → Sol k n) ↔ ∀ p, Nat.Prime p → Sol k p := by
  refine ⟨fun h p hp => h p hp.two_le, fun h n hn => ?_⟩
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (n:=n) (by omega)
  exact (h p hp).lift (by omega) d

end Ese
