module

public import SymmetricTableauxAndCodingBounds.SymSwitch

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section

namespace SymmetricTableauxAndCodingBounds.Lattice

open Finset Paths
open scoped Classical

variable {m L k : ℕ} {R : Type*} [CommRing R]

/-- At level t the position records the number of letters smaller than t, with an offset. -/
abbrev Line (m L : ℕ) := Fin (m+1) → Fin (L+1)
abbrev Node (m L : ℕ) := Fin (m+1) ×ₗ Fin (L+1)

def step (e : Bool) (a b : ℕ) := a ≤ b ∧ (e = true → b ≤ a+1)

def good (e : Bool) (a b : ℕ) (p : Line m L) : Prop :=
  (p 0).val = a ∧ (p (Fin.last m)).val = b ∧
  ∀ i : Fin m, step e (p i.castSucc).val (p i.succ).val

def mon (x : Fin m → R) (p : Line m L) : R :=
  ∏ i : Fin m, x i ^ ((p i.succ).val - (p i.castSucc).val)

def weigh (e : Bool) (x : Fin m → R) (a b : ℕ) (p : Line m L) :=
  if good e a b p then mon x p else 0

def upper (e : Bool) (p : Line m L) (i : Fin (m+1)) :=
  if h : i.val < m then if e then p i else p (Fin.succ ⟨i.val,h⟩) else p i

def visits (e : Bool) (v : Node m L) (p : Line m L) : Prop :=
  p (ofLex v).1 ≤ (ofLex v).2 ∧ (ofLex v).2 ≤ upper e p (ofLex v).1

def splice (v : Node m L) (p q : Line m L) : Line m L :=
  fun i => if i ≤ (ofLex v).1 then p i else q i

variable {v : Node m L} {p q : Line m L} {e : Bool}

lemma cut_prefix (hp : visits e v p) (hq : visits e v q) (u : Node m L) (hu : u ≤ v) :
    visits e u (splice v p q) ↔ visits e u p := by
  rw [Prod.Lex.le_iff] at hu
  unfold visits
  rcases hu with h|⟨h,h'⟩
  · simp only [upper, splice, ite_eq_left h.le]
    split
    · next hlt =>
      have j : Fin.succ (⟨(ofLex u).1.val,hlt⟩ : Fin m) ≤ (ofLex v).1 := h
      simp only [ite_eq_left j]
    · rfl
  · rw [h]
    have ht : (ofLex u).2 ≤ upper e p (ofLex v).1 := le_trans h' hp.2
    have hs : (ofLex u).2 ≤ upper e (splice v p q) (ofLex v).1 := by
      have hq' := le_trans h' hq.2
      unfold upper at *
      split at * <;> simp [splice] at * <;> split at * <;> grind
    simp [ht, hs, splice]

lemma cut_last (hp : visits e v p) (hq : visits e v q) :
    splice v p q (Fin.last m) = q (Fin.last m) := by
  unfold splice
  split
  · next h =>
    have hv := (Fin.le_last _).antisymm h
    simp [visits, hv, upper] at hp hq
    omega
  · rfl

lemma cut_step (hp : visits e v p) (hq : visits e v q) (i : Fin m) :
    step e ((splice v p q) i.castSucc).val ((splice v p q) i.succ).val ∧
    step e ((splice v q p) i.castSucc).val ((splice v q p) i.succ).val ↔
    step e (p i.castSucc).val (p i.succ).val ∧ step e (q i.castSucc).val (q i.succ).val := by
  rcases lt_trichotomy i.castSucc (ofLex v).1 with h|h|h
  · have l : i.succ ≤ (ofLex v).1 := h
    simp [splice, h.le, l]
  · simp only [visits, ← h, upper, Fin.val_castSucc, i.isLt, ↓reduceDIte,
      Fin.eta] at hp hq
    simp only [splice, ← h, step]
    cases e <;> simp at * <;> omega
  · have l : ¬i.succ ≤ (ofLex v).1 := not_le.mpr (lt_trans h Fin.castSucc_lt_succ)
    simp [splice, not_le.mpr h, l, and_comm]

lemma cut_mon (hp : visits e v p) (hq : visits e v q) (x : Fin m → R) :
    mon x (splice v p q) * mon x (splice v q p) = mon x p * mon x q := by
  unfold mon
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← pow_add, ← pow_add]
  congr 1
  rcases lt_trichotomy i.castSucc (ofLex v).1 with h|h|h
  · have l : i.succ ≤ (ofLex v).1 := h
    simp [splice, h.le, l]
  · simp only [visits, ← h, upper, Fin.val_castSucc, i.isLt, ↓reduceDIte,
      Fin.eta] at hp hq
    simp only [splice, ← h]
    cases e <;> simp at * <;> omega
  · have l : ¬i.succ ≤ (ofLex v).1 := not_le.mpr (lt_trans h Fin.castSucc_lt_succ)
    simp [splice, not_le.mpr h, l, add_comm]

def latticeSwitch (e : Bool) (x : Fin m → R) (A B : Fin k → ℕ) (L : ℕ) :
    Switch (visits (m := m) (L := L) e) (fun i j => weigh e x (A i) (B j)) where
  cut := splice
  before := cut_prefix
  twice := by
    intro v p q _ _
    funext i
    unfold splice
    split <;> rfl
  factor := by
    intro v p q hp hq a b c d
    have g : good e (A a) (B d) (splice v p q) ∧ good e (A b) (B c) (splice v q p) ↔
        good e (A a) (B c) p ∧ good e (A b) (B d) q := by
      have hz (r s : Line m L) : splice v r s 0 = r 0 := by simp [splice]
      simp only [good, hz, cut_last hp hq, cut_last hq hp]
      have h := cut_step hp hq
      grind
    have combine (P Q : Prop) [Decidable P] [Decidable Q] (r s : R) :
        (if P then r else 0) * (if Q then s else 0) = if P ∧ Q then r*s else 0 := by
      by_cases u : P <;> by_cases t : Q <;> simp [u,t]
    simp only [weigh, combine, g, cut_mon hp hq x]

end SymmetricTableauxAndCodingBounds.Lattice
