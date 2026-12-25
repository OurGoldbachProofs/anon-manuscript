import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace FixedResidueHughes

open Finset

def minor (a b c d : ℤ) := a*d - b*c

theorem signedMinors :
    minor 1 1 (-1) 0 = 1 ∧ minor 1 1 0 (-1) = -1 ∧
    minor (-1) 0 0 (-1) = 1 ∧
    minor 0 1 (-1) 1 - minor (-1) 1 0 1 = 2 := by decide +kernel

theorem binaryMinors :
    IsUnit (1 : ZMod 2) ∧ IsUnit (-1 : ZMod 2) ∧
    (2 : ZMod 2) = 0 ∧ ¬ IsUnit (2 : ZMod 2) := by
  refine ⟨isUnit_one, isUnit_one.neg, ?_, ?_⟩
  · decide +kernel
  · rw [show (2 : ZMod 2) = 0 by decide +kernel]
    exact not_isUnit_zero

abbrev Triple (R : Type) := R × R × R

def forms {R : Type} [CommRing R] (t : Triple R) : Triple R :=
  (t.1 + t.2.1, t.2.2 - t.1, t.2.2 - t.2.1)

theorem smith {R : Type} [CommRing R] (x y z : R) :
    (x+y) - (z-x) + (z-y) = 2*x ∧
    (x+y) + (z-x) - (z-y) = 2*y ∧
    (x+y) + (z-x) + (z-y) = 2*z := by
  constructor
  · ring
  constructor <;> ring

theorem eliminate {R : Type} [CommRing R] (x y z w : R)
    (h : x+y = z+w) (hi : (x+y)*(z*w) = (z+w)*(x*y)) :
    (x+y)*(z-x)*(z-y) = 0 := by
  linear_combination (x*y - z*(x+y)) * h - hi

theorem forms_eq {R : Type} [CommRing R] (x y z u v w : R)
    (h : forms (x,y,z) = forms (u,v,w)) :
    2*(x-u) = 0 ∧ y-v = -(x-u) ∧ z-w = x-u := by
  simp only [forms, Prod.mk.injEq] at h
  rcases h with ⟨h₁,h₂,h₃⟩
  refine ⟨?_,?_,?_⟩
  · linear_combination h₁ - h₂ + h₃
  · linear_combination h₁
  · linear_combination h₂

abbrev TwoTorsion (R : Type) [CommRing R] := {x : R // 2*x = 0}
abbrev Fiber {R : Type} [CommRing R] (b : Triple R) :=
  {t : Triple R // forms t = b}

theorem fiberBound {R : Type} [CommRing R] (b : Triple R)
    [Finite (TwoTorsion R)] :
    Nat.card (Fiber b) ≤ Nat.card (TwoTorsion R) := by
  cases isEmpty_or_nonempty (Fiber b) with
  | inl h => simp
  | inr h =>
    obtain ⟨⟨⟨u,v,w⟩,h₀⟩⟩ := h
    let f : Fiber b → TwoTorsion R := fun t =>
      ⟨t.val.1-u, (forms_eq _ _ _ u v w (t.property.trans h₀.symm)).1⟩
    apply Nat.card_le_card_of_injective f
    rintro ⟨⟨x,y,z⟩,ht⟩ ⟨⟨x',y',z'⟩,ht'⟩ h'
    have hx : x-u = x'-u := congrArg Subtype.val h'
    have he := forms_eq x y z x' y' z' (ht.trans ht'.symm)
    have : x = x' := sub_left_inj.mp hx
    subst x'
    simp only [sub_self, neg_zero, sub_eq_zero] at he
    exact Subtype.ext (by simp [he.2.1, he.2.2])

theorem intTorsion (m : ℕ) [NeZero m] :
    Nat.card (TwoTorsion (ZMod m)) ≤ 2 := by
  have hv (x : TwoTorsion (ZMod m)) :
      x.val.val = 0 ∨ 2*x.val.val = m := by
    have hd : m ∣ 2*x.val.val := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_two,
        ZMod.natCast_zmod_val]
      exact x.property
    obtain ⟨k,hk⟩ := hd
    have hlt := ZMod.val_lt x.val
    rcases k with _|_|k
    · rw [Nat.mul_zero] at hk
      omega
    · exact Or.inr (by simpa using hk)
    · change 2*x.val.val = m * (k+2) at hk
      have hm := Nat.mul_le_mul_left m (show 2 ≤ k+2 by omega)
      omega
  let f : TwoTorsion (ZMod m) → Bool := fun x => decide (x.val.val = 0)
  have inj : Function.Injective f := by
    intro x y he
    have hx := hv x
    have hy := hv y
    simp only [f, decide_eq_decide] at he
    apply Subtype.ext
    apply ZMod.val_injective m
    omega
  simpa using Nat.card_le_card_of_injective f inj

abbrev GaussMod (a : GaussianInt) := GaussianInt ⧸ Ideal.span {a}

theorem gaussianCode (a : GaussianInt) :
    ∃ f : TwoTorsion (GaussMod a) → Bool × Bool, Function.Injective f := by
  let π := Ideal.Quotient.mk (Ideal.span {a})
  have lift (x : TwoTorsion (GaussMod a)) :
      ∃ z t : GaussianInt, π z = x.val ∧ 2*z = a*t := by
    obtain ⟨z,hz⟩ := (show Function.Surjective π from Ideal.Quotient.mk_surjective) x.val
    have hz' : π (2*z) = 0 := by rw [map_mul, map_ofNat, hz, x.property]
    obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz')
    exact ⟨z,t,hz,ht⟩
  choose z t hz ht using lift
  refine ⟨fun x => (decide ((t x).re % 2 = 0), decide ((t x).im % 2 = 0)), ?_⟩
  intro x y he
  simp only [Prod.mk.injEq, decide_eq_decide] at he
  let w : GaussianInt := ⟨(t x).re / 2 - (t y).re / 2, (t x).im / 2 - (t y).im / 2⟩
  have hw : t x - t y = 2*w := by
    rw [two_mul]
    apply Zsqrtd.ext
    · simp only [Zsqrtd.re_sub, Zsqrtd.re_add, w]
      omega
    · simp only [Zsqrtd.im_sub, Zsqrtd.im_add, w]
      omega
  apply Subtype.ext
  rw [← hz, ← hz]
  apply Ideal.Quotient.eq.mpr
  apply Ideal.mem_span_singleton.mpr
  refine ⟨w, mul_left_cancel₀ (show (2 : GaussianInt) ≠ 0 by norm_num) ?_⟩
  rw [mul_sub, ht, ht, ← mul_sub, hw]
  ring

theorem gaussianKernel (a : GaussianInt) (b : Triple (GaussMod a)) :
    Nat.card (Fiber b) ≤ 4 := by
  obtain ⟨f,hf⟩ := gaussianCode a
  let := Finite.of_injective f hf
  exact (fiberBound b).trans ((Nat.card_le_card_of_injective f hf).trans (by simp))

def triples (m : ℕ) : Finset (Triple ℕ) :=
  ((range (m+1)) ×ˢ (range (m+1)) ×ˢ (range (m+1))).filter
    fun d => d.1 * d.2.1 * d.2.2 = m

def tauThree (m : ℕ) := (triples m).card

def multiples (m d k : ℕ) : Finset (ZMod m) :=
  (range k).image fun t => ((d*t : ℕ) : ZMod m)

theorem memMultiples {m a k : ℕ} [NeZero m] (hak : a*k=m)
    (x : ZMod m) (hx : a ∣ x.val) : x ∈ multiples m a k := by
  obtain ⟨t,ht⟩ := hx
  apply mem_image.mpr
  refine ⟨t,mem_range.mpr ?_,?_⟩
  · by_contra! he
    have hl := Nat.mul_le_mul_left a he
    rw [hak, ← ht] at hl
    exact (ZMod.val_lt x).not_ge hl
  · rw [← ht, ZMod.natCast_zmod_val]

def boxes (m : ℕ) (d : Triple ℕ) : Finset (Triple (ZMod m)) :=
  multiples m d.1 (d.2.1*d.2.2) ×ˢ
  multiples m d.2.1 (d.1*d.2.2) ×ˢ multiples m d.2.2 (d.1*d.2.1)

theorem boxCard (m : ℕ) (d : Triple ℕ) (hd : d ∈ triples m) :
    (boxes m d).card ≤ m^2 := by
  have eq := (mem_filter.mp hd).2
  simp only [boxes, card_product]
  have hu (a k : ℕ) : (multiples m a k).card ≤ k :=
    card_image_le.trans (card_range k).le
  exact (Nat.mul_le_mul (hu _ _) (Nat.mul_le_mul (hu _ _) (hu _ _))).trans
    (by rw [← eq]; ring_nf; exact le_rfl)

theorem productCover {m : ℕ} [NeZero m] (u v w : ZMod m)
    (h : u*v*w = 0) : (u,v,w) ∈ (triples m).biUnion (boxes m) := by
  have hm : 0 < m := NeZero.pos m
  have hd : m ∣ u.val*v.val*w.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [Nat.cast_mul, ZMod.natCast_zmod_val, h]
  obtain ⟨ab,c,hab,hc,eq⟩ := Nat.dvd_mul.mp hd
  obtain ⟨a,b,ha,hb,he⟩ := Nat.dvd_mul.mp hab
  subst ab
  have ha' := Nat.le_of_dvd hm (show a ∣ m from ⟨b*c, by rw [← eq, mul_assoc]⟩)
  have hb' := Nat.le_of_dvd hm (show b ∣ m from ⟨a*c, by rw [← eq]; ring⟩)
  have hc' := Nat.le_of_dvd hm (show c ∣ m from ⟨a*b, by rw [← eq, mul_comm]⟩)
  apply mem_biUnion.mpr
  refine ⟨(a,b,c), ?_, ?_⟩
  · simp [triples,ha',hb',hc',eq]
  · simp only [boxes, mem_product]
    exact ⟨memMultiples (by rw [← mul_assoc,eq]) u ha,
      memMultiples (by rw [← eq]; ring) v hb, memMultiples (by rw [← eq]; ring) w hc⟩

def momentCore (m : ℕ) [NeZero m] : Finset (Triple (ZMod m)) :=
  univ.filter fun t => (forms t).1 * (forms t).2.1 * (forms t).2.2 = 0

theorem integerMoment (m : ℕ) [NeZero m] :
    (momentCore m).card ≤ 2*m^2*tauThree m := by
  let s := (triples m).biUnion (boxes m)
  have hs : s.card ≤ tauThree m * m^2 := by
    apply card_biUnion_le.trans
    exact (sum_le_sum (fun d hd => boxCard m d hd)).trans (by simp [tauThree])
  have hmap (t) (ht : t ∈ momentCore m) : forms t ∈ s :=
    productCover _ _ _ (mem_filter.mp ht).2
  apply (card_le_mul_card_image_of_maps_to hmap 2 ?_).trans
  · exact (Nat.mul_le_mul_left 2 hs).trans (by rw [mul_comm (tauThree m),mul_assoc])
  intro b _
  let r := (momentCore m).filter fun t => forms t = b
  let f : ↥r → Fiber b := fun t => ⟨t.val,(mem_filter.mp t.property).2⟩
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (congrArg (fun t : Fiber b => t.val) he)
  rw [← Nat.card_eq_finsetCard r]
  exact (Nat.card_le_card_of_injective f hf).trans ((fiberBound b).trans (intTorsion m))

end FixedResidueHughes
