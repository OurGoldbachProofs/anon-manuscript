import GraphMatroidZenithCore.LatinBoard
import GraphMatroidZenithCore.GeneralOrbit

noncomputable section
namespace GraphMatroidZenith

open Finset

abbrev LatinIndex (p k m : ℕ) := (Fin k × ZMod p) ⊕ Fin m

variable {p k m : ℕ} [Fact p.Prime]

local notation "I" => LatinIndex p k m

def latinMove (m : ℕ) (v : LongStep p k) : Equiv.Perm (LatinIndex p k m) where
  toFun := Sum.map (fun i => (i.1,i.2 + v i.1)) id
  invFun := Sum.map (fun i => (i.1,i.2 - v i.1)) id
  left_inv := by rintro (⟨a,b⟩|c) <;> simp
  right_inv := by rintro (⟨a,b⟩|c) <;> simp

theorem latinIndex_card : Fintype.card I = k * p + m := by
  simp [LatinIndex, ZMod.card]

theorem latinMove_zero : latinMove m (0 : LongStep p k) = 1 := by
  ext (⟨a,b⟩|c) <;> simp [latinMove]

theorem latinMove_add (v u : LongStep p k) :
    latinMove m (v + u) = latinMove m v * latinMove m u := by
  ext (⟨a,b⟩|c) <;> simp [latinMove, add_comm, add_left_comm]

theorem latinMove_mul (v : LongStep p k) (n : ℕ) :
    latinMove m (fun i => (n : ZMod p) * v i) = latinMove m v ^ n := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, pow_zero]
    exact latinMove_zero
  | succ n ih =>
    rw [pow_succ, ← ih, ← latinMove_add]
    congr 1
    ext i
    simp [add_mul]

theorem latinMove_sign (hp : 5 ≤ p) (v : LongStep p k) :
    Equiv.Perm.sign (latinMove m v) = 1 := by
  have h : (Equiv.Perm.sign (latinMove m v)) ^ p = 1 := by
    rw [← map_pow, ← latinMove_mul, ZMod.natCast_self]
    simp only [zero_mul]
    change Equiv.Perm.sign (latinMove m (0 : LongStep p k)) = 1
    rw [latinMove_zero, map_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (latinMove m v)) with h₁|h₁
  · exact h₁
  have ho := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  rw [h₁, ho.neg_one_pow] at h
  exact ((show (-1 : ℤˣ) ≠ 1 by decide) h).elim

def latinAct (g : LongRot p k) (x : ↥(latinAll I)) : ↥(latinAll I) :=
  ⟨_, latinShift_mem (latinMove m g.1) (latinMove m g.2) x.val x.property⟩

theorem latinAct_zero (x : ↥(latinAll I)) : latinAct 0 x = x := by
  apply Subtype.ext
  simp only [latinAct, Prod.fst_zero, Prod.snd_zero, latinMove_zero, latinShift]
  ext ⟨i,j⟩ <;> rfl

theorem latinAct_add (g h : LongRot p k) (x : ↥(latinAll I)) :
    latinAct (g+h) x = latinAct g (latinAct h x) := by
  apply Subtype.ext
  simp only [latinAct, Prod.fst_add, Prod.snd_add, latinMove_add, latinShift]
  ext ⟨i,j⟩ <;> rfl

def LatinFixed (g : LongRot p k) (D : LatinBoard I) : Prop :=
  ∀ i j, D (latinMove m g.1 i,latinMove m g.2 j) = D (i,j)

theorem latinFixed_of_rename {g : LongRot p k} {D : LatinBoard I}
    (h : latinRename (latinMove m g.1) (latinMove m g.2) D = D) : LatinFixed g D := by
  intro i j
  conv_lhs => rw [← h, latinRename_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem latinFixed_act {g : LongRot p k} {x : ↥(latinAll I)} (h : latinAct g x = x) :
    LatinFixed g x.val.1 ∧ LatinFixed g x.val.2.1 ∧ LatinFixed g x.val.2.2 := by
  have he := congrArg Subtype.val h
  have hh := Prod.mk.inj he
  exact ⟨latinFixed_of_rename hh.1,latinFixed_of_rename (Prod.mk.inj hh.2).1,
    latinFixed_of_rename (Prod.mk.inj hh.2).2⟩

theorem latinFixed_iter {g : LongRot p k} {D : LatinBoard I} (h : LatinFixed g D)
    (i j : I) (n : ℕ) : D ((latinMove m g.1 ^ n) i,(latinMove m g.2 ^ n) j) = D (i,j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    exact (h _ _).trans ih

theorem latinFixed_row {g : LongRot p k} {D : LatinBoard I} (h : LatinFixed g D)
    {i : I} (hi : latinMove m g.1 i = i) {b : Fin k} (hb : g.2 b ≠ 0) (x y : ZMod p) :
    D (i,Sum.inl (b,x)) = D (i,Sum.inl (b,y)) := by
  let t := (x-y) / g.2 b
  have hi' (n : ℕ) : (latinMove m g.1 ^ n) i = i := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hi]
  have hh := latinFixed_iter h i (Sum.inl (b,y)) t.val
  rw [hi', ← latinMove_mul, ZMod.natCast_zmod_val] at hh
  change D (i,Sum.inl (b,y + t * g.2 b)) = _ at hh
  rwa [show y + t * g.2 b = x by unfold t; rw [div_mul_cancel₀ _ hb, add_sub_cancel]] at hh

end GraphMatroidZenith
