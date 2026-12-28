module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseConverse
public import ErdosStrausSierpinskiAndEgyptianSystems.EseDivisor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese

def OneTest (k n : ℕ) : Prop :=
  ∃ a d f : ℕ, 0 < a ∧ 0 < d ∧ 0 < f ∧ f ∣ k*a*a*d+1 ∧ k*a*d ∣ n+f

def TwoTest (k n : ℕ) : Prop :=
  ∃ a b e : ℕ, 0 < a ∧ 0 < b ∧ 0 < e ∧ e ∣ a+b ∧ k*a*b ∣ n+e

variable {k n x y z : ℕ}

theorem testsOfChart (h : Chart k n x y z) : OneTest k n ∨ TwoTest k n := by
  rcases h with ⟨a,b,c,d,e,f,h⟩|⟨a,b,c,d,e,f,h⟩
  · obtain ⟨ha,_,_,hd,_,hf,_,_,_,_,_,_,_,_,_,_,_,_,_,u,v,_⟩ := h
    exact Or.inl ⟨a,d,f,ha,hd,hf,⟨e,by nlinarith only [v]⟩,⟨c,by nlinarith only [u]⟩⟩
  · obtain ⟨ha,hb,_,_,he,_,_,_,_,_,_,_,_,_,u,v,_⟩ := h
    exact Or.inr ⟨a,b,e,ha,hb,he,⟨c,by nlinarith only [v]⟩,⟨d,by nlinarith only [u]⟩⟩

theorem primeDivisorCriterion (hp : n.Prime) (hk : 4 ≤ k) (kn : ¬ n ∣ k) :
    Sol k n ↔ OneTest k n ∨ TwoTest k n := by
  constructor
  · rintro ⟨x,y,z,h⟩
    rcases elsholtzTao hp hk kn h with a|a|a <;> exact testsOfChart a
  rintro (⟨a,d,f,ha,hd,_,h,g⟩|⟨a,b,e,ha,hb,_,h,g⟩)
  · exact divisorI hp.pos ha hd g h
  · exact rosatiII hp.pos ha hb h g

end Ese
