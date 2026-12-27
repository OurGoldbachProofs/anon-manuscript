import BergeFulkersonAndCubicMatchingSystems.BfmFlowerInflation
import BergeFulkersonAndCubicMatchingSystems.BfmTriangleContract

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Flower

namespace Tri

variable {V E : Type} [DecidableEq E]

theorem portTest (G : Maz.Graph V E) (v : V) (i : Fin 3) :
    source G (.inl (slot (G.star v) i)) = (v,i) ↔ G.left (slot (G.star v) i) = v := by
  constructor
  · exact fun h => congrArg Prod.fst h
  · intro h
    simp only [source, h, indexSlot _ (G.distinctAt v)]

def shorten (d : Line V E → Dir) (e : E) : Dir := d (.inl e)

variable [DecidableEq V]

theorem outerPort (G : Maz.Graph V E) (v : V) (i : Fin 3) (d : Line V E → Dir) :
    outward (source G) d (v,i) (.inl (slot (G.star v) i)) =
      outward G.left (shorten d) v (slot (G.star v) i) := by
  simp only [outward, portTest, shorten]

theorem readPort (G : Maz.Graph V E) (v : V) (i : Fin 3) (d : Line V E → Dir) :
    atVertex (star G) (source G) d (v,i) =
      (outward G.left (shorten d) v (slot (G.star v) i),
        d (.inr (v, back i)), turn (d (.inr (v, front i)))) := by
  have hn : front (front i) ≠ i := (by decide : ∀ j, front (front j) ≠ j) i
  simp only [atVertex, star, outerPort]
  simp [outward, source, fb, hn]

theorem readTriangle (G : Maz.Graph V E) (v : V) (d : Line V E → Dir)
    (h : ∀ a, Legal (atVertex (star G) (source G) d a)) :
    Triangle (atVertex G.star G.left (shorten d) v)
      (d (.inr (v,0))) (d (.inr (v,1))) (d (.inr (v,2))) := by
  have hv (i : Fin 3) := h (v,i)
  simp only [readPort] at hv
  exact ⟨hv 0, hv 1, hv 2⟩

theorem projectDirected (G : Maz.Graph V E) (h : Directed (star G) (source G)) :
    ∃ D : Fin 6 → E → Dir,
      (∀ j v, Legal (atVertex G.star G.left (D j) v)) ∧
      (∀ e, Balanced (fun j => D j e)) ∧
      ∀ v, Function.Injective (fun j => atVertex G.star G.left (D j) v) := by
  obtain ⟨D,hv,he⟩ := h
  have ht (v : V) (j : Fin 6) := readTriangle G v (D j) (hv j)
  have ho (v : V) (e : E) : Balanced (fun j => outward G.left (shorten (D j)) v e) := by
    by_cases hh : G.left e = v
    · simpa only [outward, ite_eq_left hh, shorten] using he (.inl e)
    · simpa only [outward, ite_eq_right hh, shorten] using balTurn (he (.inl e))
  have hl (v : V) := contractLegal _ _ _ _ (ht v)
    (ho v (G.star v).1) (ho v (G.star v).2.1) (ho v (G.star v).2.2)
  exact ⟨fun j => shorten (D j), fun j v => hl v j, fun e => he (.inl e),
    fun v => contractInjective _ _ _ _ (ht v)
      (he (.inr (v,0))) (he (.inr (v,1))) (he (.inr (v,2))) (hl v)⟩

end Tri

end Bfm.Flower
