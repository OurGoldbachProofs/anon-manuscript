import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Nat.Find

/-! A reduction to coherence on a row-finite grid. The trivialization
principle is an explicit hypothesis throughout. Digits are indexed
from zero, so the row h denotes the coefficient of p^(-h-1). -/

noncomputable section
open scoped Classical
namespace CondensedZenith.Coherence

variable {J : Type}
abbrev Cell (J : Type) := (J × ℕ) × ℕ
abbrev Labels (J : Type) := Cell J → ℤ

structure Weight (J : Type) where
  value : J → ℕ → ℕ
  escapes : ∀ j k, ∃ n, ∀ i ≥ n, k ≤ value j i

def region (a : Weight J) : Set (Cell J) :=
  {x | a.value x.1.1 x.2 ≤ x.1.2}

def box (f : J × ℕ → ℕ) : Set (Cell J) :=
  {x | x.2 ≤ f x.1}

def label (f : J × ℕ → ℕ) (j : J) (i : ℕ) :=
  if h : ∃ k, i ≤ f (j,k) then Nat.find h else i

lemma label_le (f : J × ℕ → ℕ) (j : J) (i k : ℕ) (h : i ≤ f (j,k)) :
    label f j i ≤ k := by
  have he : ∃ t, i ≤ f (j,t) := ⟨k,h⟩
  rw [label,dite_eq_left he]
  exact Nat.find_min' he h

lemma label_escapes (f : J × ℕ → ℕ) (j : J) (k : ℕ) :
    ∃ n, ∀ i ≥ n, k ≤ label f j i := by
  induction k with
  | zero => exact ⟨0,fun _ _ => Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨max n (max (k+1) (f (j,k)+1)),fun i hi => ?_⟩
    have hl := hn i (by omega)
    unfold label at hl ⊢
    split
    next h =>
      rw [dite_eq_left h] at hl
      have he := Nat.find_spec h
      by_contra! hs
      have hz : Nat.find h = k := by omega
      rw [hz] at he
      omega
    next => omega

def fromBox (f : J × ℕ → ℕ) : Weight J := ⟨label f,label_escapes f⟩

def bound (a : Weight J) (r : J × ℕ) := (a.escapes r.1 (r.2+1)).choose

lemma small (a : Weight J) : region a ⊆ box (bound a) := by
  rintro ⟨⟨j,k⟩,i⟩ h
  change a.value j i ≤ k at h
  change i ≤ (a.escapes j (k+1)).choose
  by_contra! hi
  have := (a.escapes j (k+1)).choose_spec i hi.le
  omega

lemma cofinal (f : J × ℕ → ℕ) : box f ⊆ region (fromBox f) :=
  fun x hx => label_le f x.1.1 x.2 x.1.2 hx

def difference (S : Set (Cell J)) (u v : Labels J) : Set (Cell J) := {x | x ∈ S ∧ u x ≠ v x}

def principle (J : Type) : Prop :=
  ∀ z : (J × ℕ → ℕ) → Labels J,
    (∀ f g, (difference (box f ∩ box g) (z f) (z g)).Finite) →
    ∃ t, ∀ f, (difference (box f) t (z f)).Finite

theorem transfer (hp : principle J) (z : Weight J → Labels J)
    (hz : ∀ a b, (difference (region a ∩ region b) (z a) (z b)).Finite) :
    ∃ t, ∀ a, (difference (region a) t (z a)).Finite := by
  obtain ⟨t,ht⟩ := hp (fun f => z (fromBox f)) (fun f g =>
    (hz _ _).subset (fun _ h => ⟨⟨cofinal f h.1.1,cofinal g h.1.2⟩,h.2⟩))
  refine ⟨t,fun a => ((ht (bound a)).union (hz (fromBox (bound a)) a)).subset ?_⟩
  intro x hx
  have hb := small a hx.1
  by_cases h : t x = z (fromBox (bound a)) x
  · exact Or.inr ⟨⟨cofinal _ hb,hx.1⟩,fun e => hx.2 (h.trans e)⟩
  exact Or.inl ⟨hb,h⟩

end CondensedZenith.Coherence
