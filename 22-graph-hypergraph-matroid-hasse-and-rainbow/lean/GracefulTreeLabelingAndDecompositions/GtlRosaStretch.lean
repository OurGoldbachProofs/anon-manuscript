import GracefulTreeLabelingAndDecompositions.GtlRosaBase
import GracefulTreeLabelingAndDecompositions.GtlRosaIndex

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} {G : SimpleGraph V} {m k : ℕ} {f : V → ℕ}

def stretch (f : V → ℕ) (k m i : ℕ) (x : V) := if f x ≤ k then f x else f x+i*m

theorem stretch_inj (h : Function.Injective f) (i : ℕ) :
    Function.Injective (stretch f k m i) := by
  intro x y e
  apply h
  unfold stretch at e
  split_ifs at e <;> omega

theorem stretch_forward (h : IsAlpha G m k f) {x y : V} (a : G.Adj x y)
    {d : ℕ} (p : 0 < d) (s : f x + d = f y) (i : ℕ) :
    stretch f k m i x + (i*m+d) = stretch f k m i y := by
  have := h.cross a
  unfold stretch
  split_ifs <;> omega

theorem stretch_recover (h : IsAlpha G m k f) {x y : V} (a : G.Adj x y)
    {d i : ℕ} (p : 0 < d) (s : stretch f k m i x + d = stretch f k m i y) :
    f x < f y ∧ d = i*m+(f y-f x) := by
  have := h.cross a
  unfold stretch at s
  split_ifs at s <;> omega

theorem IsAlpha.starters (h : IsAlpha G m k f) (r : ℕ) :
    Starters G (r*m) (fun i : Fin r => stretch f k m i) where
  bound := by
    intro i x
    have := offset_bound (m := m) i
    have := h.bound x
    unfold stretch
    split <;> omega
  inj _ := stretch_inj h.inj _
  cover := by
    intro d a b
    obtain ⟨i,l,p,q,rfl⟩ := split_interval a b
    obtain ⟨x,y,e,s⟩ := h.toIsGraceful.oriented p q
    exact ⟨i,x,y,e,stretch_forward h e p s i⟩
  rigid := by
    intro i j x y u v d a b p s t
    obtain ⟨u₁,u₂⟩ := stretch_recover h a p s
    obtain ⟨v₁,v₂⟩ := stretch_recover h b p t
    have := h.bound y
    have := h.bound v
    obtain ⟨e,g⟩ := separate_intervals (by omega) (by omega) (by omega) (by omega)
      (u₂.symm.trans v₂)
    exact ⟨Fin.ext e,h.toIsGraceful.rigid (d := f y-f x) a b (by omega) (by omega) (by omega)⟩

end GracefulTreeLabelingAndDecompositions
