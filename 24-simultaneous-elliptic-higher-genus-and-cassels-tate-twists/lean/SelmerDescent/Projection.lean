import SelmerDescent.Weil
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.Projection

/-- Exponents of a,b,d,e,f,t,u in collected order. -/
abbrev Word := Fin 32 × Fin 16 × Fin 8 × Fin 4 × Fin 2 × Fin 4 × Fin 2

/-- The ring test, affine and dihedral coordinates, and two central characters.
The last character can take either value on t. -/
def detect (tSign : ℕ) (w : Word) :=
  let (i,j,k,l,m,v,u) := w
  (i.val%8, j.val%8, k,l,m,
   (i.val + 12*j.val + 16*k.val)%32,
   (i.val + 30*j.val + 4*k.val + 24*l.val + 16*m.val)%32,
   (v.val + 2*u.val)%4,(tSign*v.val+u.val)%2)

lemma central (tSign : ℕ) (v v' : Fin 4) (u u' : Fin 2)
    (a : (v.val+2*u.val)%4 = (v'.val+2*u'.val)%4)
    (b : (tSign*v.val+u.val)%2 = (tSign*v'.val+u'.val)%2) : v = v' ∧ u = u' := by
  have e : v.val % 2 = v'.val % 2 := by omega
  have f : (tSign*v.val)%2 = (tSign*v'.val)%2 := by rw [Nat.mul_mod,e,← Nat.mul_mod]
  omega

theorem injective (tSign : ℕ) : Function.Injective (detect tSign) := by
  rintro ⟨i,j,k,l,m,v,u⟩ ⟨i',j',k',l',m',v',u'⟩ e
  simp only [detect,Prod.mk.injEq] at e
  obtain ⟨a,b,rfl,rfl,rfl,x,y,z,w⟩ := e
  obtain ⟨rfl,rfl⟩ := central tSign _ _ _ _ z w
  have ei : i = i' := by omega
  have ej : j = j' := by omega
  subst_vars
  rfl

theorem word_count : Fintype.card Word * (2 * 256) = 2 ^ 27 := by
  simp only [Word,Fintype.card_prod,Fintype.card_fin]; decide

end SelmerDescent.Projection
