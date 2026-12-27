import BergeFulkersonAndCubicMatchingSystems.BfmClawBarrier

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm

namespace Flower

variable {k : Nat}

def longFactor (e : Edge k) : Bool := decide (e.2 ≠ .ab ∧ e.2 ≠ .dc)

def rim (v : Vertex k) : Bool := decide (v.2 = .a)

theorem twoRegular (k : Nat) : Factor (graph k) longFactor := by
  rintro ⟨i,t⟩
  cases t <;> rfl

theorem respectsRim (e : Edge k) (h : longFactor e = true) : rim (src e) = rim (dst e) := by
  rcases e with ⟨i,t⟩
  cases t <;> first | rfl | contradiction

/-- Any binary cut avoiding the factor is constant on each indicated
side, hence these two nonempty parts are exactly its components. -/
theorem rimComponents (p : Vertex k → Bool)
    (h : ∀ e, longFactor e = true → p (src e) = p (dst e))
    (v w : Vertex k) (he : rim v = rim w) : p v = p w := by
  have bc (i : Col k) : p (i,.b) = p (i,.c) := h (i,.bc) rfl
  have bd (i : Col k) : p (i,.b) = p (i,.d) := h (i,.bd) rfl
  have aa (i : Col k) : p (i,.a) = p (next i,.a) := h (i,.aa) rfl
  have cd (i : Col k) : p (i,.c) = p (next i,.d) := h (i,.cd) rfl
  have allA := carryAll (k := k) (fun i => p (i,.a) = p (0,.a)) rfl
    (fun i hi => (aa i).symm.trans hi)
  have allB := carryAll (k := k) (fun i => p (i,.b) = p (0,.b)) rfl
    (fun i hi => (bd (next i)).trans ((cd i).symm.trans ((bc i).symm.trans hi)))
  have same (u : Vertex k) : p u = if rim u then p (0,.a) else p (0,.b) := by
    rcases u with ⟨i,t⟩
    cases t
    · exact allA i
    · exact allB i
    · exact (bc i).symm.trans (allB i)
    · exact (bd i).symm.trans (allB i)
  rw [same v, same w, he]

def partEquiv (k : Nat) (t : Bool) :
    {v : Vertex k // rim v = t} ≃ Col k × {u : Node // decide (u = Node.a) = t} where
  toFun v := (v.val.1,⟨v.val.2,v.property⟩)
  invFun v := ⟨(v.1,v.2.val),v.2.property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem oddParts (k : Nat) (t : Bool) :
    Fintype.card {v : Vertex k // rim v = t} =
      (2*k+3) * (if t then 1 else 3) ∧
    Fintype.card {v : Vertex k // rim v = t} % 2 = 1 := by
  rw [Fintype.card_congr (partEquiv k t), Fintype.card_prod, Fintype.card_fin]
  have eq : Fintype.card {u : Node // decide (u = Node.a) = t} = if t then 1 else 3 := by
    cases t <;> decide
  rw [eq]
  cases t <;> simp
  omega

theorem flowerOddPair (k : Nat) :
    ¬ Tait k ∧ Factor (graph k) longFactor ∧
    (∀ e : Edge k, longFactor e = true → rim (src e) = rim (dst e)) ∧
    (∀ p : Vertex k → Bool,
      (∀ e, longFactor e = true → p (src e) = p (dst e)) →
      ∀ v w, rim v = rim w → p v = p w) ∧
    (∀ t, Fintype.card {v : Vertex k // rim v = t} % 2 = 1) :=
  ⟨flowerNotTait k,twoRegular k,respectsRim,rimComponents,fun t => (oddParts k t).2⟩

end Flower

end Bfm
