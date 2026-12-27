import BergeFulkersonAndCubicMatchingSystems.BfmMazQuotient

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Maz

/-! Total edge-weight arrays provide a common indexing on the cut.
Only the restrictions on the two retained vertex sets matter. -/

variable {V E : Type} {G : Graph V E} {f : V → Bool}

def Cross (G : Graph V E) (f : V → Bool) (e : E) : Prop :=
  f (G.left e) ≠ f (G.right e)

def OnSide (G : Graph V E) (f : V → Bool) (t : Bool) (m : Fin 6 → E → ℕ) : Prop :=
  ∀ i v, f v = t → degree (m i) (G.star v) = 1

theorem OnSide.permute {m : Fin 6 → E → ℕ} {t : Bool} (h : OnSide G f t m)
    (σ : Fin 6 ≃ Fin 6) : OnSide G f t (fun i => m (σ i)) :=
  fun i => h (σ i)

def joined (G : Graph V E) (f : V → Bool) (m n : Fin 6 → E → ℕ)
    (i : Fin 6) (e : E) : ℕ := if f (G.left e) then m i e else n i e

theorem join_pm {m n : Fin 6 → E → ℕ} (hm : OnSide G f true m)
    (hn : OnSide G f false n) (h : ∀ e, Cross G f e → ∀ i, m i e = n i e)
    (i : Fin 6) : PM G (joined G f m n i) := by
  intro v
  have hh : ∀ e, occurs e (G.star v) → joined G f m n i e =
      if f v then m i e else n i e := by
    intro e he
    unfold joined
    rcases (G.incident v e).mp he with h₁ | h₂
    · rw [h₁]
    · rw [← h₂]
      by_cases hc : Cross G f e
      · rw [h e hc i]
        simp
      · rw [show f (G.left e) = f (G.right e) from not_not.mp hc]
  unfold degree
  rw [hh _ (Or.inl rfl), hh _ (Or.inr (Or.inl rfl)), hh _ (Or.inr (Or.inr rfl))]
  cases ht : f v
  · exact hn i v ht
  · exact hm i v ht

theorem glue {m n : Fin 6 → E → ℕ}
    (dm : Double m) (dn : Double n) (hm : OnSide G f true m)
    (hn : OnSide G f false n) (h : ∀ e, Cross G f e → ∀ i, m i e = n i e) : BF G := by
  refine ⟨joined G f m n, join_pm hm hn h, fun e => ?_⟩
  cases he : f (G.left e)
  · simp only [six, joined, he, Bool.false_eq_true, ↓reduceIte]
    exact dn e
  · simp only [six, joined, he, ↓reduceIte]
    exact dm e

def collapse (f : V → Bool) (t : Bool) (r : {v // f v = t}) (v : V) :
    {v // f v = t} := if h : f v = t then ⟨v,h⟩ else r

theorem collapse_stable (t : Bool) (r : {v // f v = t}) (e : E)
    (h : ¬ Cross G f e) (v : {v // f v = t}) :
    occurs e (G.star v.val) ↔ Touch G (collapse f t r) v e := by
  rw [G.incident]
  have he : f (G.left e) = f (G.right e) := not_not.mp h
  unfold Touch Survives collapse
  by_cases ht : f (G.right e) = t
  · simp only [ht, he.trans ht, ↓reduceDIte, ← Subtype.val_inj, G.proper, ne_eq,
      not_false_eq_true, true_and]
  · have hn : f (G.left e) ≠ t := fun k => ht (he.symm.trans k)
    have hl : G.left e ≠ v.val := fun k => hn ((congrArg f k).trans v.property)
    have hr : G.right e ≠ v.val := fun k => ht ((congrArg f k).trans v.property)
    simp [hl, hr, ht, hn]

variable [Fintype V] [Finite E]

theorem Minimal.empty_boundary (h : Minimal G) (hc : ∀ e, ¬ Cross G f e)
    (t : Bool) (hs : ∀ b : Bool, ∃ v, f v = b) :
    ∃ m, Double m ∧ OnSide G f t m := by
  obtain ⟨a, ha⟩ := hs t
  obtain ⟨b, hb⟩ := hs (!t)
  have hn : f b ≠ t := by rw [hb]; simp
  let r : {v // f v = t} := ⟨a,ha⟩
  have H : CubicMap G (collapse f t r) (fun v => G.star v.val) :=
    ⟨fun v => G.distinctAt _, fun v e => collapse_stable t r e (hc e) v⟩
  have hs' : Fintype.card {v // f v = t} < Fintype.card V :=
    Fintype.card_subtype_lt (p := fun v => f v = t) hn
  obtain ⟨m,dm,hm⟩ := h.quotient H hs'
  exact ⟨m,dm, fun i v hv => hm i ⟨v,hv⟩⟩

/-- No nontrivial vertex bipartition has empty boundary. -/
theorem Minimal.connected (h : Minimal G) (hc : ∀ e, ¬ Cross G f e)
    (u v : V) : f u = f v := by
  by_contra hn
  have hs : ∀ b : Bool, ∃ w, f w = b := by
    intro b
    by_cases hu : f u = b
    · exact ⟨u,hu⟩
    · exact ⟨v,by cases hb : f v <;> cases ha : f u <;> cases b <;> simp_all⟩
  obtain ⟨m,dm,hm⟩ := h.empty_boundary hc true hs
  obtain ⟨n,dn,hn⟩ := h.empty_boundary hc false hs
  exact h.fails (glue dm dn hm hn (fun e he => (hc e he).elim))

end Bfm.Maz
