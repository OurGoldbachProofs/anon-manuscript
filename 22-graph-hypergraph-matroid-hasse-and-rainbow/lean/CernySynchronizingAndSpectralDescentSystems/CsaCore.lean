import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.ModEq

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CernySynchronizingAndSpectralDescentSystems

structure DFA (Q L : Type) where
  step : L → Q → Q

variable {Q L : Type}

def act (A : DFA Q L) (w : List L) (x : Q) : Q :=
  w.foldl (fun q a => A.step a q) x

theorem act_cons (A : DFA Q L) (a : L) (w : List L) (x : Q) :
    act A (a :: w) x = act A w (A.step a x) := rfl

theorem act_append (A : DFA Q L) (u w : List L) (x : Q) :
    act A (u ++ w) x = act A w (act A u x) := by
  simp only [act, List.foldl_append]

def Resets (A : DFA Q L) (w : List L) : Prop := ∃ y, ∀ x, act A w x = y

def IsSynchronizing (A : DFA Q L) : Prop := ∃ w, Resets A w

def Spectrum (A : DFA Q L) (n : ℕ) : Prop := ∃ w, Resets A w ∧ w.length = n

noncomputable def resetLen (A : DFA Q L) : ℕ := by
  classical
  exact if h : ∃ n, Spectrum A n then Nat.find h else 0

def CernyBound [Fintype Q] (A : DFA Q L) : Prop :=
  IsSynchronizing A ∧ resetLen A ≤ (Fintype.card Q - 1)^2

theorem shortest {A : DFA Q L} (h : IsSynchronizing A) : Spectrum A (resetLen A) := by
  classical
  obtain ⟨w, hw⟩ := h
  have H : ∃ n, Spectrum A n := ⟨_, w, hw, rfl⟩
  unfold resetLen
  rw [dite_eq_left H]
  exact Nat.find_spec H

theorem resetLen_le {A : DFA Q L} {w : List L} (h : Resets A w) :
    resetLen A ≤ w.length := by
  classical
  have H : ∃ n, Spectrum A n := ⟨_, w, h, rfl⟩
  unfold resetLen
  rw [dite_eq_left H]
  exact Nat.find_min' H ⟨w,h,rfl⟩

theorem bound_of_word [Fintype Q] {A : DFA Q L} {w : List L}
    (h : Resets A w) (he : w.length ≤ (Fintype.card Q - 1)^2) : CernyBound A :=
  ⟨⟨w,h⟩, (resetLen_le h).trans he⟩

variable [Fintype Q] [DecidableEq Q]

def pre (A : DFA Q L) (w : List L) (S : Finset Q) : Finset Q :=
  Finset.univ.filter (fun x => act A w x ∈ S)

theorem mem_pre (A : DFA Q L) (w : List L) (S : Finset Q) (x : Q) :
    x ∈ pre A w S ↔ act A w x ∈ S := by
  simp [pre]

theorem pre_nil (A : DFA Q L) (S : Finset Q) : pre A [] S = S := by
  ext q
  exact mem_pre A [] S q

theorem pre_append (A : DFA Q L) (u w : List L) (S : Finset Q) :
    pre A (u ++ w) S = pre A u (pre A w S) := by
  ext q
  simp only [mem_pre, act_append]

def ExtendsIn (A : DFA Q L) (S : Finset Q) (k : ℕ) : Prop :=
  ∃ w, w.length ≤ k ∧ S.card < (pre A w S).card

theorem singular_start {A : DFA Q L} (h : IsSynchronizing A) (hn : 2 ≤ Fintype.card Q) :
    ∃ (a : L) (q : Q), 2 ≤ (pre A [a] {q}).card := by
  by_contra hno
  have hi (a : L) : Function.Injective (A.step a) := by
    intro x y hxy
    by_contra hne
    apply hno
    refine ⟨a, A.step a y, ?_⟩
    have sub : ({x,y} : Finset Q) ⊆ pre A [a] {A.step a y} := by
      intro z hz
      rw [mem_pre, Finset.mem_singleton]
      change A.step a z = A.step a y
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hxy
      · rfl
    simpa [hne] using Finset.card_le_card sub
  have hall (w : List L) : Function.Injective (act A w) := by
    induction w with
    | nil => exact Function.injective_id
    | cons a w ih => exact ih.comp (hi a)
  obtain ⟨w, q, hw⟩ := h
  have small : Fintype.card Q ≤ 1 := Fintype.card_le_one_iff.mpr
    (fun x y => hall w ((hw x).trans (hw y).symm))
  omega

theorem assemble {A : DFA Q L} (h : IsSynchronizing A) (hn : 2 ≤ Fintype.card Q)
    (d : ℕ)
    (grow : ∀ S : Finset Q, 2 ≤ S.card → S.card < Fintype.card Q →
      ∃ w, S.card < (pre A w S).card ∧ w.length ≤ d * ((pre A w S).card - S.card)) :
    ∃ w, Resets A w ∧ w.length ≤ 1 + d * (Fintype.card Q - 2) := by
  have finish (k : ℕ) (S : Finset Q) (hs : 2 ≤ S.card) (hk : Fintype.card Q - S.card = k) :
      ∃ w, pre A w S = Finset.univ ∧ w.length ≤ d * k := by
    induction k using Nat.strong_induction_on generalizing S with
    | ind k ih =>
      have hle := Finset.card_le_univ S
      by_cases hc : S.card < Fintype.card Q
      · obtain ⟨u, hu, hlen⟩ := grow S hs hc
        have hle' := Finset.card_le_univ (pre A u S)
        obtain ⟨v,hv,hl⟩ := ih (Fintype.card Q - (pre A u S).card) (by omega)
          (pre A u S) (by omega) rfl
        refine ⟨v ++ u, by rw [pre_append, hv], ?_⟩
        rw [List.length_append]
        apply (Nat.add_le_add hl hlen).trans
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left _ (by omega)
      · exact ⟨[], by rw [pre_nil, (Finset.card_eq_iff_eq_univ S).mp (by omega)], Nat.zero_le _⟩
  obtain ⟨a,q,ha⟩ := singular_start h hn
  obtain ⟨w,hw,hl⟩ := finish _ (pre A [a] {q}) ha rfl
  refine ⟨w ++ [a], ⟨q, fun x => ?_⟩, ?_⟩
  · have hq : x ∈ pre A (w ++ [a]) {q} := by rw [pre_append, hw]; exact Finset.mem_univ _
    simpa only [mem_pre, Finset.mem_singleton] using hq
  · rw [List.length_append, List.length_singleton, Nat.add_comm]
    exact Nat.add_le_add_left (hl.trans (Nat.mul_le_mul_left _ (by omega))) _

end CernySynchronizingAndSpectralDescentSystems
