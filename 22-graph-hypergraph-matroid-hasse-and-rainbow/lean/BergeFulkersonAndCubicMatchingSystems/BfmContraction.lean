import BergeFulkersonAndCubicMatchingSystems.BfmFourJoins
import BergeFulkersonAndCubicMatchingSystems.BfmFlowerLift
import BergeFulkersonAndCubicMatchingSystems.BfmTriangleLocal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm

namespace Flower.Tri

variable {V E : Type}

/-- Restriction to original edges leaves a parity subgraph. -/
theorem restrictParity (G : Maz.Graph V E) {m : Line V E → Bool}
    (h : Perfect (star G) m) : Parity G.star (fun e => m (.inl e)) := by
  have t : ∀ a b c x y w : Bool,
      a.toNat + w.toNat + y.toNat = 1 →
      b.toNat + x.toNat + w.toNat = 1 →
      c.toNat + y.toNat + x.toNat = 1 →
      (a.toNat + b.toNat + c.toNat) % 2 = 1 := by decide
  exact fun v => t (m (.inl (G.star v).1)) (m (.inl (G.star v).2.1)) (m (.inl (G.star v).2.2))
    (m (.inr (v,0))) (m (.inr (v,1))) (m (.inr (v,2))) (h (v,0)) (h (v,1)) (h (v,2))

/-- The six odd degrees on a triangle sum to six. Every one must equal one. -/
theorem descendBF (G : Maz.Graph V E) (h : BF (star G)) : BF G.star := by
  obtain ⟨m,hm,he⟩ := h
  let j := fun i e => m i (.inl e)
  refine ⟨j, fun i v => ?_, fun e => he (.inl e)⟩
  let n := fun r₀ => Maz.degree (weight (j r₀)) (G.star v)
  have pos (r₀) : 1 ≤ n r₀ := by
    have q : n r₀ % 2 = 1 := restrictParity G (hm r₀) v
    omega
  have eq : count6 n = 6 := by
    have a := he (.inl (G.star v).1)
    have b := he (.inl (G.star v).2.1)
    have c := he (.inl (G.star v).2.2)
    simp only [count6, n, Maz.degree, weight, j]
    unfold Twice at a b c
    omega
  exact fullHits n pos eq i

theorem inflationIffBF (G : Maz.Graph V E) : BF (star G) ↔ BF G.star :=
  ⟨descendBF G, liftBF G⟩

/-- Three even subgraphs whose union contains every edge. -/
def EvenCover (g : V → Star E) : Prop :=
  ∃ a b c, EvenRow g a ∧ EvenRow g b ∧ EvenRow g c ∧
    ∀ e, a e = true ∨ b e = true ∨ c e = true

theorem parityComplement {g : V → Star E} {a : E → Bool} :
    Parity g a ↔ EvenRow g (fun e => !(a e)) := by
  unfold Parity EvenRow
  have t : ∀ x y w : Bool, (x.toNat + y.toNat + w.toNat) % 2 = 1 ↔
      ((!x).toNat + (!y).toNat + (!w).toNat) % 2 = 0 := by decide
  exact forall_congr' fun v => t (a (g v).1) (a (g v).2.1) (a (g v).2.2)

theorem evenComplement {g : V → Star E} {a : E → Bool} (h : EvenRow g a) :
    Parity g (fun e => !(a e)) := by
  apply parityComplement.mpr
  simpa only [Bool.not_not] using h

theorem extensionUses (G : Maz.Graph V E) (m : E → Bool) (e : Line V E)
    (h : extendJoin G m e = true) : m (original G e) = true := by
  rcases e with e | ⟨v,i⟩
  · exact h
  · simp only [extendJoin, alone, Bool.and_eq_true] at h
    exact h.1.1

theorem inflationIffFR (G : Maz.Graph V E) : FR (star G) ↔ EvenCover G.star := by
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,h⟩
    refine ⟨_,_,_, parityComplement.mp (restrictParity G ha),
      parityComplement.mp (restrictParity G hb), parityComplement.mp (restrictParity G hc), ?_⟩
    intro e
    have he := h (.inl e)
    cases eq : a (.inl e) <;> cases eb : b (.inl e) <;> cases ec : c (.inl e) <;>
      simp_all only [Bool.not_true, Bool.not_false, true_or, or_true, and_self, not_true_eq_false]
  · rintro ⟨a,b,c,ha,hb,hc,h⟩
    refine ⟨_,_,_,joinPerfect G (evenComplement ha), joinPerfect G (evenComplement hb),
      joinPerfect G (evenComplement hc), ?_⟩
    rintro e ⟨u,v,w⟩
    have x := extensionUses G _ e u
    have y := extensionUses G _ e v
    have t := extensionUses G _ e w
    rcases h (original G e) with he | he | he
    · simp [he] at x
    · simp [he] at y
    · simp [he] at t

end Flower.Tri

end Bfm
