module

public import SymmetricTableauxAndCodingBounds.SymLattice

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

variable {p : Line m L} {e : Bool} {a b : ℕ}

lemma bounds (hp : good e a b p) (t : Fin (m+1)) :
    a ≤ (p t).val ∧ (p t).val ≤ b := by
  have h : Monotone (fun i => (p i).val) := Fin.monotone_iff_le_succ.mpr fun i => (hp.2.2 i).1
  rw [← hp.1, ← hp.2.1]
  exact ⟨h (Fin.zero_le t), h (Fin.le_last t)⟩

def move (l a c : ℕ) (p : Line m L) : Line m l :=
  fun t => ⟨min l ((p t).val - a + c), Nat.lt_succ_of_le (min_le_left _ _)⟩

variable {c d l : ℕ}

lemma move_val (hp : good e a b p) (hd : d ≤ l) (he : a+d = b+c) (t : Fin (m+1)) :
    (move l a c p t).val = (p t).val - a + c := by
  have := bounds hp t
  exact min_eq_right (by omega)

lemma move_good (hp : good e a b p) (hd : d ≤ l) (he : a+d = b+c) :
    good e c d (move l a c p) := by
  refine ⟨?_, ?_, fun i => ?_⟩
  · rw [move_val hp hd he, hp.1]; omega
  · rw [move_val hp hd he, hp.2.1]
    have := bounds hp 0
    omega
  · rw [move_val hp hd he, move_val hp hd he]
    have := hp.2.2 i
    refine ⟨by have := this.1; omega, fun h => ?_⟩
    have := this.2 h
    omega

lemma move_twice (hp : good e a b p) (hd : d ≤ l) (he : a+d = b+c) :
    move L c a (move l a c p) = p := by
  funext t
  apply Fin.ext
  have h := bounds hp t
  rw [move_val (move_good hp hd he) (show b ≤ L by rw [← hp.2.1]; omega)
    (show c+b = d+a by omega), move_val hp hd he]
  omega

lemma move_mon (x : Fin m → R) (hp : good e a b p) (hd : d ≤ l) (he : a+d = b+c) :
    mon x (move l a c p) = mon x p := by
  refine prod_congr rfl fun i _ => ?_
  rw [move_val hp hd he, move_val hp hd he]
  congr 1
  have := bounds hp i.succ
  have := bounds hp i.castSucc
  omega

def row (e : Bool) (x : Fin m → R) (r : ℤ) :=
  if r < 0 then 0 else ∑ p : Line m r.toNat, weigh e x 0 r.toNat p

/-- A weak row is a complete homogeneous polynomial. A strict row is elementary. -/
def complete (x : Fin m → R) (r : ℤ) := row false x r
def elementary (x : Fin m → R) (r : ℤ) := row true x r

theorem row_translate (e : Bool) (x : Fin m → R) (a b : ℕ) (hb : b ≤ L) :
    (∑ p : Line m L, weigh e x a b p) = row e x ((b : ℤ) - a) := by
  unfold row weigh
  split
  · refine sum_eq_zero fun p _ => ite_eq_right ?_
    intro hp
    have := bounds hp 0
    omega
  · let d := ((b : ℤ) - a).toNat
    have he : a + d = b + 0 := by omega
    have hf : 0 + b = d + a := by omega
    rw [← sum_filter, ← sum_filter]
    refine sum_bij' (fun p _ => move d a 0 p) (fun p _ => move L 0 a p) ?_ ?_ ?_ ?_ ?_
    · exact fun p h => mem_filter.mpr ⟨mem_univ _, move_good (mem_filter.mp h).2 le_rfl he⟩
    · exact fun p h => mem_filter.mpr ⟨mem_univ _, move_good (mem_filter.mp h).2 hb hf⟩
    · exact fun p h => move_twice (mem_filter.mp h).2 le_rfl he
    · exact fun p h => move_twice (mem_filter.mp h).2 hb hf
    · exact fun p h => (move_mon x (mem_filter.mp h).2 le_rfl he).symm

theorem row_zero (e : Bool) (x : Fin m → R) : row e x 0 = 1 := by
  simp [row, weigh, good, step, mon, Fin.eq_zero]

theorem row_negative (e : Bool) (x : Fin m → R) {r : ℤ} (h : r < 0) : row e x r = 0 :=
  ite_eq_left h

lemma length_bound (hp : good true a b p) : b ≤ a + m := by
  have h (t : Fin (m+1)) : (p t).val ≤ a + t.val := by
    induction t using Fin.induction with
    | zero => simp [hp.1]
    | succ i ih =>
      have h := (hp.2.2 i).2 rfl
      simp only [Fin.val_castSucc] at ih
      rw [Fin.val_succ]
      omega
  simpa [hp.2.1] using h (Fin.last m)

theorem elementary_above (x : Fin m → R) {r : ℤ} (h : m < r) : elementary x r = 0 := by
  unfold elementary row
  split
  · rfl
  refine sum_eq_zero fun p _ => ite_eq_right ?_
  intro hp
  have := length_bound hp
  omega

end SymmetricTableauxAndCodingBounds.Lattice
