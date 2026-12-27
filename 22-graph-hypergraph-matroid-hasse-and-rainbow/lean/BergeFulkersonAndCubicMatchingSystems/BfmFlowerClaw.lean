import BergeFulkersonAndCubicMatchingSystems.BfmFlowerInflationGraph

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Flower

namespace Tri

variable {V E : Type}

def Adj (G : Maz.Graph V E) (x y : V) : Prop :=
  ∃ e, (G.left e = x ∧ G.right e = y) ∨ (G.right e = x ∧ G.left e = y)

/-- No vertex has three pairwise distinct independent neighbours. -/
def ClawFree (G : Maz.Graph V E) : Prop :=
  ∀ v a b c, Adj G v a → Adj G v b → Adj G v c → a ≠ b → a ≠ c → b ≠ c →
    Adj G a b ∨ Adj G a c ∨ Adj G b c

theorem neighbourUnique (G : Maz.Graph V E) {v a b : V} {e : E}
    (h : (G.left e = v ∧ G.right e = a) ∨ (G.right e = v ∧ G.left e = a))
    (g : (G.left e = v ∧ G.right e = b) ∨ (G.right e = v ∧ G.left e = b)) : a = b := by
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rcases g with ⟨g₁,g₂⟩ | ⟨g₁,g₂⟩
  · exact h₂.symm.trans g₂
  · exact (G.proper e (h₁.trans g₁.symm)).elim
  · exact (G.proper e (g₁.trans h₁.symm)).elim
  · exact h₂.symm.trans g₂

variable [DecidableEq E]

theorem innerAdj (G : Maz.Graph V E) {a b : Point V} (h : a.1 = b.1) (hne : a ≠ b) :
    Adj (inflate G) a b := by
  rcases a with ⟨u,i⟩
  rcases b with ⟨v,j⟩
  change u = v at h
  subst v
  have ht : ∀ x y : Fin 3, x ≠ y → ∃ t,
      (front t = x ∧ back t = y) ∨ (back t = x ∧ front t = y) := by decide
  obtain ⟨t,h₀⟩ := ht i j (fun he => hne (by rw [he]))
  refine ⟨.inr (u,t), ?_⟩
  simpa [inflate, source, target] using h₀

theorem outsideEdge (G : Maz.Graph V E) (v a : Point V)
    (ha : Adj (inflate G) v a) (hne : a.1 ≠ v.1) :
    let e : Line V E := .inl (slot (G.star v.1) v.2)
    (source G e = v ∧ target G e = a) ∨ (target G e = v ∧ source G e = a) := by
  rcases ha with ⟨e,he⟩
  rcases e with d | ⟨u,i⟩
  · have hh : d = slot (G.star v.1) v.2 := (extPort _ _ _ _).mpr
      (he.imp (fun h => h.1) (fun h => h.1))
    rw [← hh]
    exact he
  · rcases he with ⟨hv,ha⟩ | ⟨hv,ha⟩ <;>
      exact (hne (((congrArg Prod.fst ha : u = a.1)).symm.trans (congrArg Prod.fst hv : u = v.1))).elim

theorem clawFree (G : Maz.Graph V E) : ClawFree (inflate G) := by
  intro v a b c ha hb hc hab hac hbc
  have h (x y : Point V) (hx : Adj (inflate G) v x) (hy : Adj (inflate G) v y)
      (hne : x ≠ y) (he : x.1 ≠ v.1) : y.1 = v.1 := by
    by_contra hh
    exact hne (neighbourUnique (inflate G) (e := .inl (slot (G.star v.1) v.2))
      (outsideEdge G v x hx he) (outsideEdge G v y hy hh))
  by_cases h₁ : a.1 = v.1
  · by_cases h₂ : b.1 = v.1
    · exact .inl (innerAdj G (h₁.trans h₂.symm) hab)
    · exact .inr (.inl (innerAdj G (h₁.trans (h b c hb hc hbc h₂).symm) hac))
  · exact .inr (.inr (innerAdj G ((h a b ha hb hab h₁).trans (h a c ha hc hac h₁).symm) hbc))

end Tri

end Bfm.Flower
