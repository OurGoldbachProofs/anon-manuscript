import TotalColoringConjecture.TccCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TotalColoringConjecture

variable {V : Type*} {G H : SimpleGraph V} {x y z : V}

def Pair (x y a b : V) : Prop := (a = x ∧ b = y) ∨ (a = y ∧ b = x)

theorem Pair.flip {a b : V} (h : Pair x y a b) : Pair x y b a := by
  unfold Pair at *
  tauto

def cut (G : SimpleGraph V) (x y : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ ¬ Pair x y a b
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun q => h.2 q.flip⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem cut_lt (h : G.Adj x y) : cut G x y < G :=
  lt_of_le_not_ge (fun _ _ q => q.1) fun q => (q h).2 (.inl ⟨rfl,rfl⟩)

noncomputable def patch (e : V → V → ℕ) (x y : V) (c : ℕ) (a b : V) : ℕ := by
  classical
  exact if Pair x y a b then c else e a b

theorem patched (e : V → V → ℕ) (c : ℕ) {a b : V} (h : Pair x y a b) :
    patch e x y c a b = c := by
  simp [patch,h]

theorem kept (e : V → V → ℕ) (c : ℕ) {a b : V} (h : ¬ Pair x y a b) :
    patch e x y c a b = e a b := by
  simp [patch,h]

structure EdgeProper (G : SimpleGraph V) (e : V → V → ℕ) : Prop where
  sym : ∀ {a b}, G.Adj a b → e a b = e b a
  inj : ∀ {a b d}, G.Adj a b → G.Adj a d → e a b = e a d → b = d

theorem insertEdge {e : V → V → ℕ} {c : ℕ} (h : EdgeProper (cut G x y) e)
    (hx : ∀ b, (cut G x y).Adj x b → c ≠ e x b)
    (hy : ∀ b, (cut G x y).Adj y b → c ≠ e y b) :
    EdgeProper G (patch e x y c) := by
  have key : ∀ a b d, Pair x y a b → (cut G x y).Adj a d → c ≠ e a d := by
    rintro a b d (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact hx d
    · exact hy d
  constructor
  · intro a b q
    by_cases p : Pair x y a b
    · rw [patched e c p, patched e c p.flip]
    · rw [kept e c p, kept e c (fun r => p r.flip)]
      exact h.sym ⟨q,p⟩
  intro a b d q r t
  by_cases p : Pair x y a b
  · by_cases u : Pair x y a d
    · unfold Pair at *
      grind
    rw [patched e c p, kept e c u] at t
    exact (key a b d p ⟨r,u⟩ t).elim
  by_cases u : Pair x y a d
  · rw [kept e c p, patched e c u] at t
    exact (key a d b u ⟨q,p⟩ t.symm).elim
  rw [kept e c p, kept e c u] at t
  exact h.inj ⟨q,p⟩ ⟨r,u⟩ t

variable [Fintype V]

noncomputable def nb (G : SimpleGraph V) (x : V) : Finset V := by
  classical
  exact Finset.univ.filter (G.Adj x)

noncomputable def deg (G : SimpleGraph V) (x : V) := (nb G x).card

theorem memnb : z ∈ nb G x ↔ G.Adj x z := by simp [nb]

theorem deg_eq (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : deg G x = G.degree x := by
  have h : nb G x = G.neighborFinset x := by ext; simp [memnb]
  rw [deg,h]
  rfl

theorem deg_mono (h : H ≤ G) (x : V) : deg H x ≤ deg G x :=
  Finset.card_le_card fun _ a => memnb.mpr (h (memnb.mp a))

theorem cut_degree (h : G.Adj x y) :
    deg (cut G x y) x + 1 = deg G x ∧ deg (cut G x y) y + 1 = deg G y := by
  classical
  have ha : nb (cut G x y) x = (nb G x).erase y := by
    ext z
    simp [memnb,cut,Pair,h.ne,and_comm]
  have hb : nb (cut G x y) y = (nb G y).erase x := by
    ext z
    simp [memnb,cut,Pair,h.ne.symm,and_comm]
  unfold deg
  rw [ha,hb]
  exact ⟨Finset.card_erase_add_one (memnb.mpr h),Finset.card_erase_add_one (memnb.mpr h.symm)⟩

theorem minimalFailure (P : SimpleGraph V → Prop) (q : ¬ P G) :
    ∃ H ≤ G, ¬ P H ∧ ∀ K < H, P K := by
  classical
  induction G using WellFoundedLT.induction with
  | ind G ih =>
    by_cases h : ∀ K < G, P K
    · exact ⟨G,le_rfl,q,h⟩
    push Not at h
    obtain ⟨K,hK,p⟩ := h
    obtain ⟨J,l,t⟩ := ih K hK p
    exact ⟨J,l.trans hK.le,t⟩

end TotalColoringConjecture
