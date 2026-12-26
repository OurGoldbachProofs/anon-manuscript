import GraphMatroidZenithCore.LatinRotate

namespace GraphMatroidZenith
open Finset

variable {p k m : ℕ} [Fact p.Prime]
local notation "I" => LatinIndex p k m

def latinBlock (b : Fin k) (j : I) : ℕ :=
  match j with
  | Sum.inl (c,_) => if b = c then 1 else 0
  | Sum.inr _ => 0

theorem latinBlock_sum (b : Fin k) : ∑ j : I, latinBlock b j = p := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [latinBlock, sum_const, card_univ, nsmul_eq_mul, ZMod.card]
  simp [mul_ite]

theorem latinBlock_le {D : LatinBoard I} {g : LongRot p k} (h : LatinFixed g D)
    {i : I} (hi : latinMove m g.1 i = i) {b : Fin k} (hb : g.2 b ≠ 0) (x : ZMod p)
    (hx : D (i,Sum.inl (b,x)) ≠ 0) (j : I) : latinBlock b j ≤ D (i,j) := by
  rcases j with ⟨c,y⟩|k
  · by_cases hbc : b = c
    · subst c
      rw [← latinFixed_row h hi hb x y]
      simp [latinBlock, Nat.one_le_iff_ne_zero, hx]
    · simp [latinBlock,hbc]
  · simp [latinBlock]

theorem latinBlock_saturate {D : LatinBoard I} {g : LongRot p k} (h : LatinFixed g D)
    {i : I} (hi : latinMove m g.1 i = i) {b : Fin k} (hb : g.2 b ≠ 0)
    (hx : D (i,Sum.inl (b,0)) ≠ 0) (hd : ∑ j, D (i,j) = p) (j : I) :
    D (i,j) = latinBlock b j := by
  exact ((sum_eq_sum_iff_of_le (s := univ) (fun y _ => latinBlock_le h hi hb 0 hx y)).mp
    ((latinBlock_sum b).trans hd.symm) j (mem_univ _)).symm

theorem latinShort {D : LatinBoard I} {g : LongRot p k} (h : LatinFixed g D)
    (hr : LatinRegular m D) (hm : m < p) {i : I} (hi : latinMove m g.1 i = i)
    {b : Fin k} (hb : g.2 b ≠ 0) (x : ZMod p) : D (i,Sum.inl (b,x)) = 0 := by
  by_contra hx
  have hle := sum_le_sum (s := univ) (fun j _ => latinBlock_le h hi hb x hx j)
  rw [latinBlock_sum, hr.row] at hle
  omega

theorem latinShort_col {D : LatinBoard I} {g : LongRot p k} (h : LatinFixed g D)
    (hr : LatinRegular m D) (hm : m < p) {j : I} (hj : latinMove m g.2 j = j)
    {b : Fin k} (hb : g.1 b ≠ 0) (x : ZMod p) : D (Sum.inl (b,x),j) = 0 := by
  let D' : LatinBoard I := Finsupp.equivMapDomain (Equiv.prodComm _ _) D
  have hs : LatinFixed (g.2,g.1) D' := fun i k => h k i
  have hd : LatinRegular m D' := ⟨fun _ => hr.simple _,hr.col,hr.row⟩
  exact latinShort hs hd hm hj hb x

theorem latinActive {D : LatinBoard I} {g : LongRot p k} (h : LatinFixed g D)
    (hr : LatinRegular m D) (hm : m < p) (hm' : 0 < m) (hg : g ≠ 0) :
    (∃ b, g.1 b ≠ 0) ∧ (∃ b, g.2 b ≠ 0) := by
  by_cases ha : ∃ b, g.1 b ≠ 0
  · refine ⟨ha,?_⟩
    by_contra! hn
    obtain ⟨b,hb⟩ := ha
    have hz : g.2 = 0 := funext hn
    have hu (j : I) : latinMove m g.2 j = j := by rw [hz, latinMove_zero]; rfl
    have he := hr.row (Sum.inl (b,0))
    simp only [fun j => latinShort_col h hr hm (hu j) hb 0, sum_const_zero] at he
    omega
  · push Not at ha
    have hz : g.1 = 0 := funext ha
    have hb : ∃ b, g.2 b ≠ 0 := by
      by_contra! hh
      exact hg (Prod.ext hz (funext hh))
    obtain ⟨b,hb⟩ := hb
    have hu (i : I) : latinMove m g.1 i = i := by rw [hz, latinMove_zero]; rfl
    have he := hr.col (Sum.inl (b,0))
    simp only [fun i => latinShort h hr hm (hu i) hb 0, sum_const_zero] at he
    omega

theorem latinCorner {D : LatinBoard I} {g : LongRot p k} (h : LatinFixed g D)
    (hr : LatinRegular m D) (hm : m < p) (hg : ∀ b, g.1 b ≠ 0)
    (i : Fin m) {j : I} (hj : latinMove m g.2 j = j) : D (Sum.inr i,j) = 1 := by
  have hsum := hr.col j
  rw [Fintype.sum_sum_type] at hsum
  have hm0 : ∑ u : Fin k × ZMod p, D (Sum.inl u,j) = 0 :=
    sum_eq_zero fun u _ => latinShort_col h hr hm hj (hg u.1) u.2
  rw [hm0, zero_add] at hsum
  apply (sum_eq_sum_iff_of_le (s := univ) (f := fun i : Fin m => D (Sum.inr i,j))
    (g := fun _ => 1) (fun _ _ => hr.simple _)).mp _ i (mem_univ i)
  simp [hsum]

end GraphMatroidZenith
