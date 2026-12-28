import SolvableDescentAndGrunwaldSystems.SdgBoundedPrime

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

/-! The predicate at a new prime is allowed to depend on the entire earlier list.
Lists are stored with the latest prime first. -/
def history (gate : List ℕ → ℕ → Prop) (L : List ℕ) : Prop :=
  ∀ a p b, L = a ++ p :: b → gate b p

theorem history_cons (gate : List ℕ → ℕ → Prop) (L : List ℕ) (p : ℕ)
    (hL : history gate L) (hp : gate L p) : history gate (p::L) := by
  intro a q b e
  cases a with
  | nil =>
    simp only [List.nil_append,List.cons.injEq] at e
    exact e.1 ▸ e.2 ▸ hp
  | cons x a =>
    simp only [List.cons_append,List.cons.injEq] at e
    exact hL a q b e.2

def allowedPrime (gate : List ℕ → ℕ → Prop) (B : ℕ) (L : List ℕ) (p : ℕ) :=
  p ≤ B ∧ Nat.Prime p ∧ p ∉ L ∧ gate L p

def stepEstimate (gate : List ℕ → ℕ → Prop) (B : ℕ) (L : List ℕ) : Prop :=
  ∃ (a b d D : ℕ) (s : ℝ), 2 ≤ a ∧ a ≤ b ∧ b ≤ B ∧
    EffectiveGRHShortWindow (fun p => p ∉ L ∧ gate L p) d D s ∧
    chebError d D s a + chebError d D s b < (b : ℝ) - a

theorem history_extend (gate : List ℕ → ℕ → Prop) (B : ℕ) (L : List ℕ)
    (h : history (allowedPrime gate B) L) (e : stepEstimate gate B L) :
    ∃ p, history (allowedPrime gate B) (p::L) := by
  obtain ⟨a,b,d,D,s,ha,hab,hb,hh,hg⟩ := e
  obtain ⟨p,_,hp,ht,he⟩ := bounded_prime hh ha hab hg
  exact ⟨p,history_cons _ _ _ h ⟨hp.trans hb,ht,he⟩⟩

end SolvableDescentAndGrunwaldSystems
