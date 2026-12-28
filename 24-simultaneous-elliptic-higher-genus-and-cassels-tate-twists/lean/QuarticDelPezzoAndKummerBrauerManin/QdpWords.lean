module
public import QuarticDelPezzoAndKummerBrauerManin.QdpNormRows

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

variable {G : Type} [Group G] (A : Action G)

/-- One representative for each norm relation modulo the all-ones relation
on active orbits. The pivot must be active when such an orbit exists. -/
def Pivot (t : Slot) : Prop := ∀ i, A.Active i → A.Active t

structure Admissible (t : Slot) (a : Word) : Prop where
  pivot : a t = 0
  off : ∀ i, ¬ A.Active i → a i = 0
  fixed : ∀ g i, a (A.p g i) = a i
  rows : ∀ g, normRow A g a = 0

def code (t : Slot) : Submodule Bit Word where
  carrier := {a | Admissible A t a}
  zero_mem' := by constructor <;> simp
  add_mem' := by
    intro a b (ha : Admissible A t a) (hb : Admissible A t b)
    constructor
    · simp [ha.pivot,hb.pivot]
    · intro i hi; simp [ha.off i hi,hb.off i hi]
    · intro g i; simp [ha.fixed g i,hb.fixed g i]
    · intro g; rw [map_add, ha.rows, hb.rows, add_zero]
  smul_mem' := by
    intro c a (ha : Admissible A t a)
    constructor
    · simp [ha.pivot]
    · intro i hi; simp [ha.off i hi]
    · intro g i; simp [ha.fixed g i]
    · intro g; rw [map_smul, ha.rows, smul_zero]

theorem pivot_exists : ∃ t, Pivot A t := by
  by_cases h : ∃ i, A.Active i
  · obtain ⟨t,ht⟩ := h
    exact ⟨t, fun _ _ => ht⟩
  · exact ⟨0, fun i hi => (h ⟨i,hi⟩).elim⟩

def digits (a : Word) : Slot → ℤ := fun i => (a i).val

theorem read_digits (a : Word) : parity (digits a) = a := by
  funext i
  simp [parity, digits]

def symbol (a : Word) : Chain G := fun g i => flip A g i * digits a i

theorem symbol_lift (a : Word) (h : ∀ g i, a (A.p g i) = a i) :
    Integrates A (symbol A a) (digits a) := by
  intro g i
  have e : digits a (A.p g i) = digits a i := by simp only [digits, h]
  rw [e, symbol, ← mul_assoc, twice_flip]
  ring

def rep (t : Slot) (a : code A t) : cycles A :=
  ⟨symbol A a.val, (symbol_lift A a.val (show Admissible A t a.val from a.property).fixed).to_cycle
    (by rw [read_digits]; exact (show Admissible A t a.val from a.property).rows)⟩

theorem rep_lift (t : Slot) (a : code A t) : Integrates A (rep A t a).val (digits a.val) :=
  symbol_lift A a.val (show Admissible A t a.val from a.property).fixed

end Qdp
