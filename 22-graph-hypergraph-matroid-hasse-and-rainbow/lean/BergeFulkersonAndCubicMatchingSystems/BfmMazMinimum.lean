import BergeFulkersonAndCubicMatchingSystems.BfmPetersenMap
import BergeFulkersonAndCubicMatchingSystems.BfmMazEncoding
import BergeFulkersonAndCubicMatchingSystems.BfmMazRestore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Maz

/-! Reduction to simple, cyclically four-edge-connected graphs
of girth at least five. The cut conclusion is stronger: any cut
with at least two vertices on each shore has at least four edges. -/

variable {V E : Type} {G : Graph V E}

def Adj (G : Graph V E) (u v : V) : Prop := ∃ e, Link G u e v

def GirthAtLeastFive (G : Graph V E) : Prop :=
  Simple G ∧
  (∀ u v w, Adj G u v → Adj G v w → Adj G w u → False) ∧
  (∀ u v w z, u ≠ w → v ≠ z → Adj G u v → Adj G v w → Adj G w z → Adj G z u → False)

def LargeShore (f : V → Bool) (t : Bool) : Prop :=
  ∃ u v, f u = t ∧ f v = t ∧ u ≠ v

def FourBoundary (G : Graph V E) : Prop :=
  ∀ f : V → Bool, (∀ t, LargeShore f t) →
    ∃ a b c d, Cross G f a ∧ Cross G f b ∧ Cross G f c ∧ Cross G f d ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

/-- A whole cycle inside a shore gives in particular an internal edge.
The conclusion already holds when both shores merely contain an edge. -/
theorem FourBoundary.internal_edges (h : FourBoundary G) (f : V → Bool)
    (hs : ∀ t, ∃ e, f (G.left e) = t ∧ f (G.right e) = t) :
    ∃ a b c d, Cross G f a ∧ Cross G f b ∧ Cross G f c ∧ Cross G f d ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  apply h f
  intro t
  obtain ⟨e,hl,hr⟩ := hs t
  exact ⟨_,_,hl,hr,G.proper e⟩

section

variable [Fintype V] [Finite E]

theorem Minimal.girth (h : Minimal G) : GirthAtLeastFive G := by
  refine ⟨h.simple,?_,?_⟩
  · rintro u v w ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩
    exact h.no_triangle ha hb hc
  · rintro u v w z huw hvz ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨d,hd⟩
    exact h.no_square ⟨u,v,w,z,a,b,c,d,ha,hb,hc,hd,huw,hvz⟩

theorem Minimal.boundary (h : Minimal G) : FourBoundary G := by
  classical
  let _ := Fintype.ofFinite E
  intro f hs
  let F := Finset.univ.filter (Cross G f)
  have HF : ∀ e, Cross G f e ↔ e ∈ F := by simp [F]
  have h₀ : F.card ≠ 0 := by
    intro hc
    rw [Finset.card_eq_zero.mp hc] at HF
    have hn : ∀ e, ¬ Cross G f e := by simp [HF]
    obtain ⟨x,_,hx,_,_⟩ := hs true
    obtain ⟨y,_,hy,_,_⟩ := hs false
    have he := h.connected hn x y
    rw [hx,hy] at he
    contradiction
  have h₁ : F.card ≠ 1 := by
    intro hc
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hc
    exact no_single h.bridgeless f a (fun k => by simp [HF,ha])
  have h₂ : F.card ≠ 2 := by
    intro hc
    obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp hc
    exact h.no_two (show TwoCut G f a b from ⟨hab,fun k => by simp [HF,he]⟩)
  have h₃ : F.card ≠ 3 := by
    intro hc
    obtain ⟨a,b,c,hab,hac,hbc,he⟩ := Finset.card_eq_three.mp hc
    have ht : ThreeCut G f (a,b,c) :=
      ⟨⟨hab,hac,hbc⟩,fun k => by simp [occurs,HF,he]⟩
    apply h.no_three ht
    intro t
    obtain ⟨x,y,hx,hy,hne⟩ := hs (!t)
    exact ⟨x,y,by rw [hx]; simp,by rw [hy]; simp,hne⟩
  obtain ⟨a,ha,b,hb,c,hc,d,hd,hdist⟩ := Finset.three_lt_card.mp (show 3 < F.card by omega)
  exact ⟨a,b,c,d,(HF a).mpr ha,(HF b).mpr hb,(HF c).mpr hc,(HF d).mpr hd,hdist⟩

theorem Minimal.no_petersen (h : Minimal G) : ¬ Bfm.Petersen G.star :=
  fun hp => h.fails ((bf_star G).mpr (Bfm.petersenBF hp))

theorem Minimal.no_three_colour (h : Minimal G) : ¬ Bfm.Three G.star :=
  fun ht => h.no_petersen (Bfm.threePetersen ht)

end

/-- Exact reduced universal statement. -/
def Reduced (G : Graph V E) : Prop :=
  GirthAtLeastFive G → FourBoundary G → (¬ Bfm.Petersen G.star) → BF G

theorem reduced_to_universal (h : Universal Reduced) : Universal BF := by
  have H : ∀ n : ℕ, ∀ {X Y : Type} [Fintype X] [Finite Y] (K : Graph X Y),
      Fintype.card X = n → Bridgeless K → BF K := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro X Y _ _ K hc hb
      by_contra hn
      have hm : Minimal K :=
        ⟨hb,hn, fun H' hsz hb' => ih _ (hsz.trans_eq hc) H' rfl hb'⟩
      exact hn (h K hb hm.girth hm.boundary hm.no_petersen)
  intro X Y _ _ K hb
  let _ := Fintype.ofFinite X
  exact H _ K rfl hb

theorem universal_iff_reduced : Universal BF ↔ Universal Reduced :=
  ⟨fun h _ _ _ _ K hb _ _ _ => h K hb, reduced_to_universal⟩

end Bfm.Maz
