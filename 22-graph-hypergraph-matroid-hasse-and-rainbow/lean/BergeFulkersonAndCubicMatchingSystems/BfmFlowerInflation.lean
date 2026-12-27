import BergeFulkersonAndCubicMatchingSystems.BfmFlowerCuts
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Flower

namespace Tri

/-! Simultaneous triangle expansion, with each new edge indexed by
the opposite port. Parallel edges of the base retain their identity. -/

variable {V E : Type}

abbrev Point (V : Type) := V × Fin 3
abbrev Line (V E : Type) := E ⊕ Point V

def front : Fin 3 → Fin 3 := ![1, 2, 0]
def back : Fin 3 → Fin 3 := ![2, 0, 1]

theorem fb : ∀ i, front (back i) = i := by decide
theorem bf : ∀ i, back (front i) = i := by decide
theorem apart : ∀ i, front i ≠ back i := by decide

def slot (s : Star E) (i : Fin 3) : E :=
  if i = 0 then s.1 else if i = 1 then s.2.1 else s.2.2

def star (G : Maz.Graph V E) (v : Point V) : Star (Line V E) :=
  (.inl (slot (G.star v.1) v.2), .inr (v.1, back v.2), .inr (v.1, front v.2))

theorem distinct (G : Maz.Graph V E) (v : Point V) : Maz.distinct (star G v) := by
  simp [star, Maz.distinct, Ne.symm (apart v.2)]

theorem slotOccurs (s : Star E) (i : Fin 3) : Maz.occurs (slot s i) s := by
  fin_cases i
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

variable [DecidableEq E]

def index (s : Star E) (e : E) : Fin 3 :=
  if e = s.1 then 0 else if e = s.2.1 then 1 else 2

theorem indexSlot (s : Star E) (h : Maz.distinct s) (i : Fin 3) : index s (slot s i) = i := by
  fin_cases i
  · change index s s.1 = 0
    simp [index]
  · change index s s.2.1 = 1
    simp [index, Ne.symm h.1]
  · change index s s.2.2 = 2
    simp [index, Ne.symm h.2.1, Ne.symm h.2.2]

theorem slotIndex (s : Star E) (e : E) (h : Maz.occurs e s) : slot s (index s e) = e := by
  unfold index
  split
  · exact (by assumption : e = s.1).symm
  · split
    · exact (by assumption : e = s.2.1).symm
    · rcases h with h | h | h
      · contradiction
      · contradiction
      · exact h.symm

def source (G : Maz.Graph V E) : Line V E → Point V
  | .inl e => (G.left e, index (G.star (G.left e)) e)
  | .inr (v, i) => (v, front i)

def target (G : Maz.Graph V E) : Line V E → Point V
  | .inl e => (G.right e, index (G.star (G.right e)) e)
  | .inr (v, i) => (v, back i)

theorem proper (G : Maz.Graph V E) (e : Line V E) : source G e ≠ target G e := by
  rcases e with e | ⟨v,i⟩
  · exact fun h => G.proper e (congrArg Prod.fst h)
  · exact fun h => apart i (congrArg Prod.snd h)

theorem extPort (G : Maz.Graph V E) (v : V) (i : Fin 3) (e : E) :
    e = slot (G.star v) i ↔ source G (.inl e) = (v,i) ∨ target G (.inl e) = (v,i) := by
  simp only [source, target, Prod.mk.injEq]
  constructor
  · intro h
    have hi : index (G.star v) e = i := h.symm ▸ indexSlot _ (G.distinctAt v) i
    have ho := (G.incident v e).mp (h.symm ▸ slotOccurs (G.star v) i)
    rcases ho with ha | ha
    · exact .inl ⟨ha, by rw [ha, hi]⟩
    · exact .inr ⟨ha, by rw [ha, hi]⟩
  · rintro (⟨h,hi⟩ | ⟨h,hi⟩)
    · subst v
      rw [← hi]
      exact (slotIndex _ _ ((G.incident _ e).mpr (.inl rfl))).symm
    · subst v
      rw [← hi]
      exact (slotIndex _ _ ((G.incident _ e).mpr (.inr rfl))).symm

theorem incident (G : Maz.Graph V E) (v : Point V) (e : Line V E) :
    Maz.occurs e (star G v) ↔ source G e = v ∨ target G e = v := by
  rcases v with ⟨u,i⟩
  rcases e with e | ⟨w,j⟩
  · simpa [Maz.occurs, star] using extPort G u i e
  · have hf : front j = i ↔ j = back i :=
      ⟨fun h => by rw [← h, bf], fun h => by rw [h, fb]⟩
    have hb : back j = i ↔ j = front i :=
      ⟨fun h => by rw [← h, fb], fun h => by rw [h, bf]⟩
    simp [Maz.occurs, star, source, target, hf, hb]

def inflate (G : Maz.Graph V E) : Maz.Graph (Point V) (Line V E) where
  left := source G
  right := target G
  star := star G
  proper := proper G
  distinctAt := distinct G
  incident := incident G

end Tri

end Bfm.Flower
