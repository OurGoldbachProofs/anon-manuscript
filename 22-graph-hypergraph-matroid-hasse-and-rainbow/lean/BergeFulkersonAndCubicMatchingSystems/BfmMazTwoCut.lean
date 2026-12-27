import BergeFulkersonAndCubicMatchingSystems.BfmMazEndpoint

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Maz

/-! Contract the opposite side onto the chosen endpoint of a. Edge a
disappears. Edge b becomes the shortcut between the two retained
endpoints. The quotient remains bridgeless by cut lifting. -/

variable {V E : Type} {G : Graph V E} {f : V → Bool} {a b : E} {t : Bool}

def shortcut [DecidableEq E] (a b e : E) : E := if e = a then b else e

theorem shortcut_occurs [DecidableEq E] (G : Graph V E) (a b : E) (v : V) (k : E) :
    occurs k (mapStar (shortcut a b) (G.star v)) ↔
      (k ≠ a ∧ Inc G k v) ∨ (k = b ∧ Inc G a v) := by
  rw [mapStar_occurs]
  constructor
  · rintro ⟨e,he,rfl⟩
    have hi : Inc G e v := (G.incident v e).mp he
    unfold shortcut
    split <;> grind
  · rintro (⟨hk,he⟩ | ⟨rfl,he⟩)
    · exact ⟨k,(G.incident v k).mpr he, (ite_eq_right hk).symm⟩
    · exact ⟨a,(G.incident v a).mpr he, by simp [shortcut]⟩

theorem TwoCut.short_distinct [DecidableEq E] (hc : TwoCut G f a b)
    (hb : Bridgeless G) (v : V) : distinct (mapStar (shortcut a b) (G.star v)) := by
  have inj : ∀ x y, occurs x (G.star v) → occurs y (G.star v) →
      shortcut a b x = shortcut a b y → x = y := by
    intro x y hx hy h
    have hx' : Inc G x v := (G.incident v x).mp hx
    have hy' : Inc G y v := (G.incident v y).mp hy
    have hn := hc.separate hb v
    unfold shortcut at h
    grind
  have hs := G.distinctAt v
  exact ⟨fun he => hs.1 (inj _ _ (Or.inl rfl) (Or.inr (Or.inl rfl)) he),
    fun he => hs.2.1 (inj _ _ (Or.inl rfl) (Or.inr (Or.inr rfl)) he),
    fun he => hs.2.2 (inj _ _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) he)⟩

theorem TwoCut.short_cubic [DecidableEq E] (hc : TwoCut G f a b)
    (hb : Bridgeless G) (r : {v // f v = t}) (hr : Inc G a r.val) :
    CubicMap G (collapse f t r) (fun v => mapStar (shortcut a b) (G.star v.val)) := by
  refine ⟨fun v => hc.short_distinct hb _, ?_⟩
  intro v k
  rw [shortcut_occurs]
  have ha := (hc.2 a).mpr (Or.inl rfl)
  have hb' := (hc.2 b).mpr (Or.inr rfl)
  by_cases hka : k = a
  · subst k
    have ht := ha.collapse r r hr
    unfold Touch Survives
    have hn := hc.1
    grind
  by_cases hkb : k = b
  · subst k
    obtain ⟨w,hw,hi⟩ := hb'.endpoint t
    let u : {v // f v = t} := ⟨w,hw⟩
    have ht := hb'.collapse r u hi
    have hn : u ≠ r := fun he => hc.separate hb r.val hr (he ▸ (show Inc G b u.val from hi))
    have h₁ : Inc G b v.val ↔ u = v :=
      ⟨fun he => Subtype.ext (hb'.unique (u.property.trans v.property.symm) hi he),
        fun he => he ▸ (show Inc G b u.val from hi)⟩
    have h₂ : Inc G a v.val ↔ r = v :=
      ⟨fun he => Subtype.ext (ha.unique (r.property.trans v.property.symm) hr he),
        fun he => he ▸ hr⟩
    unfold Touch Survives
    grind
  have hn : ¬ Cross G f k := fun h => ((hc.2 k).mp h).elim hka hkb
  rw [← collapse_stable t r k hn v, G.incident]
  simp [hka,hkb, Inc]

theorem onSide_align {m n : Fin 6 → E → ℕ}
    (dm : Double m) (dn : Double n) (hm : OnSide G f true m) (hn : OnSide G f false n)
    (he : Cross G f a) : ∃ σ : Fin 6 ≃ Fin 6, ∀ i, m i a = n (σ i) a := by
  have arrange : ∀ x : Fin 6 → E → ℕ, ∀ b, OnSide G f b x →
      ∃ p q, ∀ i, degree (x i) (a,p,q) = 1 := by
    intro x b hx
    obtain ⟨v,hv,hi⟩ := he.endpoint b
    have hs := (G.incident v a).mpr hi
    have hh := fun i => hx i v hv
    generalize G.star v = s at hs hh
    rcases s with ⟨p,q,r⟩
    change a = p ∨ a = q ∨ a = r at hs
    rcases hs with rfl | rfl | rfl
    · exact ⟨q,r,hh⟩
    · refine ⟨p,r,fun i => ?_⟩
      have ht := hh i
      simp only [degree] at ht ⊢
      omega
    · refine ⟨p,q,fun i => ?_⟩
      have ht := hh i
      simp only [degree] at ht ⊢
      omega
  obtain ⟨p,q,hpq⟩ := arrange m true hm
  obtain ⟨u,v,huv⟩ := arrange n false hn
  obtain ⟨σ,hσ⟩ := align_three dm dn hpq huv
  exact ⟨σ,fun i => hσ i 0⟩

variable [Fintype V] [Finite E]

theorem Minimal.two_side (h : Minimal G) (hc : TwoCut G f a b) (t : Bool) :
    ∃ m, Double m ∧ OnSide G f t m ∧ ∀ i, m i a = m i b := by
  classical
  have ha := (hc.2 a).mpr (Or.inl rfl)
  obtain ⟨v,hv,hi⟩ := ha.endpoint t
  obtain ⟨w,hw,_⟩ := ha.endpoint (!t)
  have hw' : f w ≠ t := by rw [hw]; simp
  have H := hc.short_cubic h.bridgeless (t := t) ⟨v,hv⟩ hi
  obtain ⟨m,dm,hm⟩ := h.quotient H (Fintype.card_subtype_lt (p := fun v => f v = t) hw')
  refine ⟨fun i e => m i (shortcut a b e), fun e => dm _, fun i x hx => hm i ⟨x,hx⟩, ?_⟩
  intro i
  simp [shortcut,hc.1.symm]

theorem Minimal.no_two (h : Minimal G) (hc : TwoCut G f a b) : False := by
  obtain ⟨m,dm,hm,hms⟩ := h.two_side hc true
  obtain ⟨n,dn,hn,hns⟩ := h.two_side hc false
  obtain ⟨σ,hσ⟩ := onSide_align dm dn hm hn ((hc.2 a).mpr (Or.inl rfl))
  apply h.fails
  refine glue dm (double_perm dn σ) hm (hn.permute σ) ?_
  intro e he i
  rcases (hc.2 e).mp he with rfl | rfl
  · exact hσ i
  · exact (hms i).symm.trans ((hσ i).trans (hns (σ i)))

end Bfm.Maz
