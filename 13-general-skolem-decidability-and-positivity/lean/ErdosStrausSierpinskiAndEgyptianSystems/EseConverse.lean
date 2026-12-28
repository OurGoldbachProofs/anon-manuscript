module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseElsholtzTao

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese

variable {k s t n x y z a b c d e f : ℕ}

theorem Lift.triple (hs : 0 < s) (ht : 0 < t) (h : Lift k s t x y z a b c d e f) :
    Triple k (s*t) x y z := by
  obtain ⟨ha,hb,hc,hd,_,_,_,_,_,_,_,rfl,rfl,rfl,_,_,u,_⟩ := h
  exact u.triple hs ht ha hb hc hd

theorem chartSound (hn : 0 < n) (h : Chart k n x y z) : Triple k n x y z := by
  rcases h with ⟨a,b,c,d,e,f,h⟩|⟨a,b,c,d,e,f,h⟩
  · simpa only [mul_one] using h.triple hn (by decide)
  · simpa only [one_mul] using h.triple (by decide) hn

theorem chartIff (hp : n.Prime) (hk : 4 ≤ k) (kn : ¬ n ∣ k) :
    Triple k n x y z ↔ Chart k n x y z ∨ Chart k n y z x ∨ Chart k n z x y := by
  refine ⟨elsholtzTao hp hk kn,?_⟩
  rintro (h|h|h)
  · exact chartSound hp.pos h
  · exact (chartSound hp.pos h).rot.rot
  · exact (chartSound hp.pos h).rot

end Ese
