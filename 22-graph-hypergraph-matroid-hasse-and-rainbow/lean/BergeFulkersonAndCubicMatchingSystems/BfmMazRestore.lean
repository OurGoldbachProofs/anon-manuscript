import BergeFulkersonAndCubicMatchingSystems.BfmMazRows

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Maz

/-! Lift a double cover across the removed square. Both side
edges get the same two spare rows. -/

variable {V E : Type} {G : Graph V E} {S : Square G}

theorem local_binary {x : E → ℕ} {v : V} {e : E}
    (hx : degree x (G.star v) = 1) (he : Inc G e v) : x e ≤ 1 := by
  unfold degree at hx
  rcases (G.incident v e).mpr he with h | h | h <;> rw [h] <;> omega

section

variable [DecidableEq E]

def Square.restore (S : Square G) (m : Fin 6 → E → ℕ) (r p q : Fin 6 → ℕ)
    (i : Fin 6) (e : E) : ℕ :=
  if e = S.a then p i else if e = S.c then q i else
    if e = S.b ∨ e = S.d then r i else m i e

theorem Square.restore_double (S : Square G) {m : Fin 6 → E → ℕ} {r p q : Fin 6 → ℕ}
    (dm : Double m) (hr : mass r = 2) (hp : mass p = 2) (hq : mass q = 2) :
    Double (S.restore m r p q) := by
  intro e
  have he := dm e
  unfold six at he ⊢
  unfold mass at hr hp hq
  unfold restore
  split_ifs <;> assumption

theorem Square.restore_away (S : Square G) (m : Fin 6 → E → ℕ) (r p q : Fin 6 → ℕ)
    (i : Fin 6) {x : V} (hx : S.Out x) {e : E} (he : Inc G e x) :
    S.restore m r p q i e = m i e := by
  have hh := S.no_inner hx he
  unfold restore
  grind

theorem Wings.restore_pm (W : Wings S) {m : Fin 6 → E → ℕ} {r p q : Fin 6 → ℕ}
    (i : Fin 6) (hm : ∀ x, S.Out x → degree (m i) (G.star x) = 1)
    (hab : m i W.A = m i W.B) (hcd : m i W.C = m i W.D)
    (hp : m i W.A + r i + p i = 1) (hq : m i W.C + r i + q i = 1) :
    PM G (S.restore m r p q i) := by
  have hd := S.inner_distinct
  have h₁ : S.restore m r p q i S.a = p i := by simp [Square.restore]
  have h₂ : S.restore m r p q i S.b = r i := by unfold Square.restore; grind
  have h₃ : S.restore m r p q i S.c = q i := by unfold Square.restore; grind
  have h₄ : S.restore m r p q i S.d = r i := by unfold Square.restore; grind
  intro x
  by_cases hu : x = S.u
  · rw [hu,W.hu.degree,h₁,h₄,S.restore_away m r p q i W.p.property W.hA.last]
    omega
  by_cases hv : x = S.v
  · rw [hv,W.hv.degree,h₁,h₂,S.restore_away m r p q i W.q.property W.hB.last]
    omega
  by_cases hw : x = S.w
  · rw [hw,W.hw.degree,h₂,h₃,S.restore_away m r p q i W.r.property W.hC.last]
    omega
  by_cases hz : x = S.z
  · rw [hz,W.hz.degree,h₃,h₄,S.restore_away m r p q i W.s.property W.hD.last]
    omega
  have hx : S.Out x := ⟨hu,hv,hw,hz⟩
  have he := fun e h => S.restore_away m r p q i hx ((G.incident x e).mp h)
  unfold degree
  rw [he _ (Or.inl rfl),he _ (Or.inr (Or.inl rfl)),he _ (Or.inr (Or.inr rfl))]
  exact hm x hx

end

theorem Minimal.no_square [Fintype V] [Finite E] (h : Minimal G) (S : Square G) :
    False := by
  classical
  obtain ⟨W⟩ := h.wings S
  obtain ⟨m,dm,hm,hab,hcd⟩ := h.outside_rows W
  have hx : ∀ i, m i W.A ≤ 1 :=
    fun i => local_binary (hm i _ W.p.property) W.hA.last
  have hy : ∀ i, m i W.C ≤ 1 :=
    fun i => local_binary (hm i _ W.r.property) W.hC.last
  obtain ⟨r,p,q,hr,hp,hq,hxp,hyq⟩ :=
    extend_columns (fun i => m i W.A) (fun i => m i W.C) (dm W.A) (dm W.C) hx hy
  exact h.fails ⟨S.restore m r p q,
    fun i => W.restore_pm i (hm i) (hab i) (hcd i) (hxp i) (hyq i),
    S.restore_double dm hr hp hq⟩

end Bfm.Maz
