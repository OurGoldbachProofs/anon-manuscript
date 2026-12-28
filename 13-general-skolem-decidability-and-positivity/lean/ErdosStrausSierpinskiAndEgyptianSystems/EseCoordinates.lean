module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseSextuple
public import ErdosStrausSierpinskiAndEgyptianSystems.EseNormalize

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese

/-- A normalized lift, with factors s and t restored in the output triple. -/
def Lift (k s t X Y Z a b c d e f : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧ 0 < f ∧
  a.Coprime b ∧ a.Coprime c ∧ b.Coprime c ∧
  (a*b*c*d).Coprime s ∧ (a*b*d).Coprime t ∧
  X = a*b*d*s ∧ Y = a*c*d*t ∧ Z = b*c*d*t ∧ Sigma k s t a b c d e f

variable {k s t x y z : ℕ}

theorem normalLift (hs : 0 < s) (ht : 0 < t) (cx : x.Coprime t)
    (cy : y.Coprime s) (cz : z.Coprime s)
    (tr : Triple k (s*t) (x*s) (y*t) (z*t)) :
    ∃ a b c d e f, Lift k s t (x*s) (y*t) (z*t) a b c d e f := by
  obtain ⟨hx,hy,hz,v⟩ := tr
  rw [mul_comm] at hx hy hz
  obtain ⟨a,b,c,d,ha,hb,hc,hd,co,rfl,rfl,rfl,h⟩ :=
    normalize (positiveFactor hx) (positiveFactor hy) (positiveFactor hz)
      cx cy cz ((restore hs ht).mpr v)
  obtain ⟨e,he,g,j⟩ := surfaceSplit hc ha cy h
  obtain ⟨f,hf,l⟩ := sextuple ht j g
  obtain ⟨ac,bc⟩ := ratioCoprime co g
  have cs : (a*b*c*d).Coprime s := by
    simp only [Nat.coprime_mul_iff_left] at cy cz ⊢
    exact ⟨⟨⟨cy.1.1,cz.1.1⟩,cy.1.2⟩,cy.2⟩
  exact ⟨a,b,c,d,e,f,ha,hb,hc,hd,he,hf,co,ac,bc,cs,cx,rfl,rfl,rfl,l⟩

theorem uniqueLift {a b c d e f A B C D E F : ℕ} (hs : 0 < s) (ht : 0 < t)
    (h : Lift k s t x y z a b c d e f) (g : Lift k s t x y z A B C D E F) :
    a = A ∧ b = B ∧ c = C ∧ d = D ∧ e = E ∧ f = F := by
  obtain ⟨ha,hb,hc,hd,_,_,co,_,_,_,_,u,v,w,j⟩ := h
  obtain ⟨_,_,_,_,_,_,CO,_,_,_,_,U,V,W,J⟩ := g
  obtain ⟨rfl,rfl,rfl,rfl⟩ := uniqueFactors ha hb hc hd co CO
    (Nat.eq_of_mul_eq_mul_right hs (u.symm.trans U))
    (Nat.eq_of_mul_eq_mul_right ht (v.symm.trans V))
    (Nat.eq_of_mul_eq_mul_right ht (w.symm.trans W))
  obtain ⟨_,he,_,_,_,hf,_⟩ := j
  obtain ⟨_,hE,_,_,_,hF,_⟩ := J
  exact ⟨rfl,rfl,rfl,rfl,Nat.eq_of_mul_eq_mul_left hc (he.trans hE.symm),
    Nat.add_left_cancel (hf.symm.trans hF)⟩

end Ese
