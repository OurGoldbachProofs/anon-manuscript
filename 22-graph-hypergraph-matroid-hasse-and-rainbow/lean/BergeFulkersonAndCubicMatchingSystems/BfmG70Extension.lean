import BergeFulkersonAndCubicMatchingSystems.BfmG70Count

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm

namespace Flower.Tri

variable {V E : Type}

/-- Any perfect matching extending the prescribed external edges is forced. -/
theorem uniqueExtension (G : Maz.Graph V E) (m : Line V E → Bool) (j : E → Bool)
    (hm : Perfect (star G) m) (hj : ∀ e, m (.inl e) = j e) :
    m = extendJoin G j := by
  have t : ∀ a b c x y w : Bool,
      a.toNat + w.toNat + y.toNat = 1 →
      b.toNat + x.toNat + w.toNat = 1 →
      c.toNat + y.toNat + x.toNat = 1 →
      x = alone a c b ∧ y = alone b a c ∧ w = alone c b a := by decide
  funext e
  rcases e with e | ⟨v,i⟩
  · exact hj e
  · have z := t (m (.inl (G.star v).1)) (m (.inl (G.star v).2.1)) (m (.inl (G.star v).2.2))
      (m (.inr (v,0))) (m (.inr (v,1))) (m (.inr (v,2))) (hm (v,0)) (hm (v,1)) (hm (v,2))
    rw [hj,hj,hj] at z
    fin_cases i
    · exact z.1
    · exact z.2.1
    · exact z.2.2

end Flower.Tri

namespace G70

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def bySlot (x : Fin 256) (s : Star (Fin 8)) (j : Fin 3) :=
  Atlas.bit x.val (Flower.Tri.slot s j).val

theorem symbols : ∀ v, maps symbol (star v) = triple (category v) := by decide +kernel

theorem readSlot (x : Fin 256) (v : Fin 70) (j : Fin 3) :
    evalRule x (Flower.Tri.slot (graph.star v) j) = bySlot x (triple (category v)) j := by
  rw [← symbols]
  fin_cases j <;> rfl

theorem outside : ∀ (x : Fin 256) (i : Fin 8),
    Atlas.bit x.val i.val = Nat.testBit (Profiles.footprint x) i.val := by decide +kernel

theorem inside : ∀ (x : Fin 256) (c : Fin 5) (i : Fin 3),
    Flower.Tri.alone (bySlot x (triple c) i) (bySlot x (triple c) (Flower.Tri.back i))
      (bySlot x (triple c) (Flower.Tri.front i)) =
    Nat.testBit (Profiles.footprint x) (8 + 3 * c.val + i.val) := by decide +kernel

theorem footprintCorrect (x : Fin 256) (m : ExpandedEdge → Bool)
    (hm : Perfect (Flower.Tri.star graph) m)
    (hx : ∀ e, m (.inl e) = evalRule x e) (e : ExpandedEdge) :
    m e = Nat.testBit (Profiles.footprint x) (cell e).val := by
  rw [Flower.Tri.uniqueExtension graph m (evalRule x) hm hx]
  rcases e with a | ⟨v,i⟩
  · exact outside x (symbol a)
  · simp only [Flower.Tri.extendJoin, readSlot]
    exact inside x (category v) i

end G70

end Bfm
