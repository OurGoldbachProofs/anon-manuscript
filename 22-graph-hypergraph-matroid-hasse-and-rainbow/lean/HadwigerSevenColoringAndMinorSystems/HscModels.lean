module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Card

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace HadwigerSevenColoringAndMinorSystems

variable {V W X : Type} {G : SimpleGraph V} {H : SimpleGraph W} {J : SimpleGraph X}

/-- Connectivity by closure under edges inside a set. -/
def Linked (E : V → V → Prop) (S : Set V) : Prop :=
  ∀ P : V → Prop, (∀ x ∈ S, ∀ y ∈ S, E x y → P x → P y) →
    ∀ x ∈ S, ∀ y ∈ S, P x → P y

structure Model (H : SimpleGraph W) (G : SimpleGraph V) where
  bag : W → Set V
  inhabited : ∀ i, (bag i).Nonempty
  connected : ∀ i, Linked G.Adj (bag i)
  unique : ∀ {i j x}, x ∈ bag i → x ∈ bag j → i = j
  touch : ∀ {i j}, H.Adj i j → ∃ x ∈ bag i, ∃ y ∈ bag j, G.Adj x y

def IsMinor (H : SimpleGraph W) (G : SimpleGraph V) : Prop := Nonempty (Model H G)

def Excludes (G : SimpleGraph V) (k : ℕ) : Prop :=
  ¬IsMinor (⊤ : SimpleGraph (Fin k)) G

theorem subgraph_minor (f : W → V) (inj : Function.Injective f)
    (keep : ∀ {i j}, H.Adj i j → G.Adj (f i) (f j)) : IsMinor H G := by
  refine ⟨⟨fun i => {f i}, fun i => ⟨f i, rfl⟩, ?_, ?_, ?_⟩⟩
  · intro i P _ x hx y hy px
    have e : x = y := Eq.trans hx (Eq.symm hy)
    exact e ▸ px
  · intro i j x hi hj
    exact inj (Eq.trans (Eq.symm hi) hj)
  · intro i j h
    exact ⟨f i, rfl, f j, rfl, keep h⟩

theorem minor_refl (G : SimpleGraph V) : IsMinor G G :=
  subgraph_minor id Function.injective_id fun h => h

theorem minor_trans (a : IsMinor J H) (b : IsMinor H G) : IsMinor J G := by
  obtain ⟨A⟩ := a
  obtain ⟨B⟩ := b
  let S : X → Set V := fun i => {x | ∃ u ∈ A.bag i, x ∈ B.bag u}
  refine ⟨⟨S, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    obtain ⟨u, hu⟩ := A.inhabited i
    obtain ⟨x, hx⟩ := B.inhabited u
    exact ⟨x, u, hu, hx⟩
  · intro i P step x hx y hy px
    obtain ⟨u, hu, xu⟩ := hx
    obtain ⟨v, hv, yv⟩ := hy
    let Q := fun w => ∀ z ∈ B.bag w, P z
    have fill : ∀ w ∈ A.bag i, ∀ z ∈ B.bag w, P z → Q w := by
      intro w hw z hz pz
      exact fun t ht => B.connected w P
        (fun r hr s hs e => step r ⟨w, hw, hr⟩ s ⟨w, hw, hs⟩ e) z hz t ht pz
    have walk : ∀ r ∈ A.bag i, ∀ s ∈ A.bag i, H.Adj r s → Q r → Q s := by
      intro r hr s hs e qr
      obtain ⟨z, hz, t, ht, zt⟩ := B.touch e
      exact fill s hs t ht (step z ⟨r, hr, hz⟩ t ⟨s, hs, ht⟩ zt (qr z hz))
    exact A.connected i Q walk u hu v hv (fill u hu x xu px) y yv
  · intro i j x hi hj
    obtain ⟨u, hu, xu⟩ := hi
    obtain ⟨v, hv, xv⟩ := hj
    have he := B.unique xu xv
    subst v
    exact A.unique hu hv
  · intro i j e
    obtain ⟨u, hu, v, hv, uv⟩ := A.touch e
    obtain ⟨x, hx, y, hy, xy⟩ := B.touch uv
    exact ⟨x, ⟨u, hu, hx⟩, y, ⟨v, hv, hy⟩, xy⟩

theorem exclusion_mono {k : ℕ} (h : Excludes G k) (m : IsMinor H G) : Excludes H k :=
  fun bad => h (minor_trans bad m)

def quotientGraph (G : SimpleGraph V) (f : V → W) : SimpleGraph W where
  Adj i j := i ≠ j ∧ ∃ x y, f x = i ∧ f y = j ∧ G.Adj x y
  symm := ⟨by
    rintro i j ⟨ne, x, y, h, k, e⟩
    exact ⟨ne.symm, y, x, k, h, e.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem contraction_minor (f : V → W) (onto : Function.Surjective f)
    (hc : ∀ i, Linked G.Adj {x | f x = i}) : IsMinor (quotientGraph G f) G := by
  refine ⟨⟨fun i => {x | f x = i}, onto, hc, ?_, ?_⟩⟩
  · intro i j x hi hj
    exact Eq.trans (Eq.symm hi) hj
  · rintro i j ⟨_, x, y, hx, hy, e⟩
    exact ⟨x, hx, y, hy, e⟩

theorem contraction_excludes {k : ℕ} (h : Excludes G k) (f : V → W)
    (onto : Function.Surjective f) (hc : ∀ i, Linked G.Adj {x | f x = i}) :
    Excludes (quotientGraph G f) k :=
  exclusion_mono h (contraction_minor f onto hc)

theorem minor_size [Fintype V] [Fintype W] (m : IsMinor H G) :
    Fintype.card W ≤ Fintype.card V := by
  obtain ⟨M⟩ := m
  choose f hf using M.inhabited
  apply Fintype.card_le_of_injective f
  intro i j hij
  exact M.unique (hf i) (hij.symm ▸ hf j : f i ∈ M.bag j)

theorem excludes_of_small [Fintype V] {k : ℕ} (lt : Fintype.card V < k) :
    Excludes G k := by
  intro m
  have h := minor_size m
  rw [Fintype.card_fin] at h
  exact Nat.not_le_of_lt lt h

end HadwigerSevenColoringAndMinorSystems
