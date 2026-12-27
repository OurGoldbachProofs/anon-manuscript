import BergeFulkersonAndCubicMatchingSystems.BfmFlowerInflation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Flower

namespace Tri

/-! Extending a matching by its opposite triangle edges commutes
with every multiplicity function, including exact double coverage. -/

variable {V E : Type}

def original (G : Maz.Graph V E) : Line V E → E
  | .inl e => e
  | .inr (v,i) => slot (G.star v) i

theorem liftPerfect (G : Maz.Graph V E) {m : E → Bool} (h : Perfect G.star m) :
    Perfect (star G) (fun e => m (original G e)) := by
  rintro ⟨v,i⟩
  have he := h v
  unfold One at he
  fin_cases i
  · change (m (G.star v).1).toNat + (m (G.star v).2.2).toNat + (m (G.star v).2.1).toNat = 1
    omega
  · change (m (G.star v).2.1).toNat + (m (G.star v).1).toNat + (m (G.star v).2.2).toNat = 1
    omega
  · change (m (G.star v).2.2).toNat + (m (G.star v).2.1).toNat + (m (G.star v).1).toNat = 1
    omega

theorem liftCover (G : Maz.Graph V E) {n : Nat} (h : Cover n G.star) :
    Cover n (star G) := by
  obtain ⟨M,hm,he⟩ := h
  exact ⟨fun j e => M j (original G e), fun j => liftPerfect G (hm j), fun e => he _⟩

theorem liftBF (G : Maz.Graph V E) (h : BF G.star) : BF (star G) := by
  obtain ⟨M,hm,he⟩ := h
  exact ⟨fun j e => M j (original G e), fun j => liftPerfect G (hm j), fun e => he _⟩

theorem liftFR (G : Maz.Graph V E) (h : FR G.star) : FR (star G) := by
  obtain ⟨a,b,c,ha,hb,hc,he⟩ := h
  exact ⟨a ∘ original G, b ∘ original G, c ∘ original G,
    liftPerfect G ha, liftPerfect G hb, liftPerfect G hc, fun e => he _⟩

end Tri

end Bfm.Flower
