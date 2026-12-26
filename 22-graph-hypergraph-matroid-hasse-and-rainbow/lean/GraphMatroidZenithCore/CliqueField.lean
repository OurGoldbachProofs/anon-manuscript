import Mathlib.NumberTheory.Bertrand
import Mathlib.FieldTheory.Finite.Basic

/-! A single label separates the forbidden pairs over a prime field. -/

namespace GraphMatroidZenith
open Finset

theorem cliquePrime (n : ℕ) (hn : 2 ≤ n) :
    ∃ q : ℕ, q.Prime ∧ 8 * n^2 < q ∧ q < 16 * n^2 := by
  have hn' : 0 < n := by omega
  obtain ⟨q, hp, hq, hq'⟩ := Nat.exists_prime_lt_and_le_two_mul (8*n^2) (by positivity)
  have hne : q ≠ 2 * (8 * n^2) := by
    intro h
    rw [h] at hp
    exact Nat.not_prime_mul (by decide) (by omega) hp
  exact ⟨q,hp,hq,by omega⟩

variable {n q : ℕ}

def cliqueDiff (n q : ℕ) : Finset (ZMod q) :=
  ((range n).image (fun x : ℕ => (x : ZMod q))) ∪
  ((Ico 1 n).image (fun x : ℕ => -(x : ZMod q)))

theorem cliqueDiff_mem [Fact q.Prime] (x y : Fin n) : (x.val : ZMod q) - y.val ∈ cliqueDiff n q := by
  apply mem_union.mpr
  by_cases h : y.val ≤ x.val
  · exact Or.inl (mem_image.mpr ⟨x.val - y.val,mem_range.mpr (by omega),Nat.cast_sub h⟩)
  · right
    refine mem_image.mpr ⟨y.val - x.val,mem_Ico.mpr (by omega),?_⟩
    rw [Nat.cast_sub (by omega : x.val ≤ y.val),neg_sub]

theorem cliqueDiff_card : (cliqueDiff n q).card ≤ n + (n - 1) := by
  unfold cliqueDiff
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact card_image_le.trans (card_range _).le
  · exact card_image_le.trans (Nat.card_Ico _ _).le

variable [Fact q.Prime]

def cliqueBad (v : ZMod q × ZMod q) : Finset (ZMod q) :=
  univ.filter fun x => (v.1 ≠ 0 ∨ v.2 ≠ 0) ∧ v.2*x^2 + v.1*v.2*x + v.1 = 0

theorem cliqueBad_card (v : ZMod q × ZMod q) : (cliqueBad v).card ≤ 2 := by
  by_contra! h
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := two_lt_card_iff.mp h
  obtain ⟨hv,hx'⟩ := (mem_filter.mp hx).2
  have hb : v.2 ≠ 0 := by
    intro hh
    simp only [hh, zero_mul, mul_zero, add_zero, zero_add] at hx'
    exact hv.elim (· hx') (· hh)
  have pair (w : ZMod q) (hw : w ∈ cliqueBad v) (hne : x ≠ w) : x+w+v.1 = 0 := by
    have e : v.2 * (x - w) * (x+w+v.1) = 0 := by
      linear_combination hx' - (mem_filter.mp hw).2.2
    exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero hb (sub_ne_zero.mpr hne))
  exact hyz (add_left_cancel (add_right_cancel ((pair y hy hxy).trans (pair z hz hxz).symm)))

def SeparatesPairs (n : ℕ) (α : ZMod q) : Prop :=
  α ≠ 0 ∧ ∀ x y u v : Fin n,
    ((x.val : ZMod q) + (α - u.val)) * ((y.val : ZMod q) + (α⁻¹ - v.val)) - 1 = 0 ↔
      x = u ∧ y = v

theorem cliqueCast_inj (h : n ≤ q) {x y : Fin n}
    (he : (x.val : ZMod q) = y.val) : x = y := by
  have h' := congrArg ZMod.val he
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (x.isLt.trans_le h),
    Nat.mod_eq_of_lt (y.isLt.trans_le h)] at h'
  exact Fin.ext h'

theorem cliqueSeparate (hn : 2 ≤ n) (hq : 8 * n^2 < q) :
    ∃ α : ZMod q, SeparatesPairs n α := by
  let D := cliqueDiff n q
  let B := (D ×ˢ D).biUnion cliqueBad
  have hD : D.card + 1 ≤ 2*n := by
    have := cliqueDiff_card (n:=n) (q:=q)
    unfold D
    omega
  have hB : B.card ≤ D.card * D.card * 2 := by
    simpa only [card_product] using
      card_biUnion_le_card_mul (D ×ˢ D) cliqueBad 2 (fun a _ => cliqueBad_card a)
  have hsize : (insert 0 B).card < (univ : Finset (ZMod q)).card := by
    rw [card_univ,ZMod.card]
    apply lt_of_le_of_lt (card_insert_le _ _)
    have he := Nat.mul_le_mul hD hD
    nlinarith only [he,hB,hq]
  obtain ⟨α,_,ha⟩ := exists_mem_notMem_of_card_lt_card hsize
  have ha0 : α ≠ 0 := fun e => ha (mem_insert.mpr (Or.inl e))
  refine ⟨α,ha0,?_⟩
  intro x y u v
  constructor
  · intro he
    let a : ZMod q := x.val - (u.val : ZMod q)
    let b : ZMod q := y.val - (v.val : ZMod q)
    have hh : b*α^2 + a*b*α + a = 0 := by
      dsimp [a,b]
      linear_combination α*he - ((x.val : ZMod q) + α - u.val) * (mul_inv_cancel₀ ha0)
    have hnq : n ≤ q := by nlinarith only [hn,hq]
    by_contra bad
    apply ha
    refine mem_insert.mpr (Or.inr (mem_biUnion.mpr ⟨(a,b),mem_product.mpr
      ⟨cliqueDiff_mem x u,cliqueDiff_mem y v⟩,mem_filter.mpr ⟨mem_univ _,?_,hh⟩⟩))
    by_contra! h
    exact bad ⟨cliqueCast_inj hnq (sub_eq_zero.mp h.1),cliqueCast_inj hnq (sub_eq_zero.mp h.2)⟩
  · rintro ⟨rfl,rfl⟩
    linear_combination mul_inv_cancel₀ ha0

end GraphMatroidZenith
