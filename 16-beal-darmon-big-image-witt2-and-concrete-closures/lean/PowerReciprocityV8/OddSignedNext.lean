import PowerReciprocityV3.OddSymbols

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 40000

namespace TwoPrimeCorrections
open OddHilbert

/-- In the Y-unit chart the two sides have disjoint power classes. -/
abbrev noFinite (p d q : ℕ) : Prop :=
  ∀ i ∈ List.range (p*p),
    (i^p+d) % (p*p) ≠ 0 % (p*p) ∧
    (i^p+d)^(p-1) % (p*p) ≠ 1 % (p*p) ∧
    ((q*i^p) % (p*p) = 0 % (p*p) ∨ (q*i^p)^(p-1) % (p*p) = 1 % (p*p))

theorem infinity {p d q : ℕ} (hp : Nat.Prime p) (h : noFinite p d q)
    (x y z : ℤ) (he : x^p + d*y^p = q*z^p) : (p : ℤ) ∣ y := by
  have : Fact p.Prime := ⟨hp⟩
  have hv (i : ZMod (p*p)) :
      i^p + d ≠ 0 ∧ (i^p + d)^(p-1) ≠ 1 ∧
      (q*i^p = 0 ∨ (q*i^p)^(p-1) = 1) := by
    have hh := h i.val (List.mem_range.mpr i.val_lt)
    simp only [ne_eq, ← ZMod.natCast_eq_natCast_iff', Nat.cast_pow, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, Nat.cast_zero, ZMod.natCast_zmod_val] at hh
    exact hh
  let j := (y : ZMod (p*p)).val
  have hj : (j : ZMod (p*p)) = y := ZMod.natCast_zmod_val _
  have hn : ¬ IsUnit (y : ZMod (p*p)) := by
    intro hy
    obtain ⟨u,hu⟩ := isUnit_iff_exists_inv'.mp hy
    have hh := congrArg (Int.cast : ℤ → ZMod (p*p)) he
    push_cast at hh
    have hs : (u*x)^p + d = q*(u*z)^p := by
      calc
        _ = (u*x)^p + d*(u*y)^p := by rw [hu, one_pow, mul_one]
        _ = _ := by rw [mul_pow, mul_pow, mul_pow]; linear_combination u^p * hh
    obtain ⟨ha,hb,_⟩ := hv (u*x)
    rcases (hv (u*z)).2.2 with h0 | h1
    · exact ha (hs.trans h0)
    · exact hb ((congrArg (·^(p-1)) hs).trans h1)
  have hd : p ∣ j := by
    by_contra hnd
    rw [← hj, ← pow_two] at hn
    exact hn ((ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).mpr hnd)
  have hm : (j : ℤ) ≡ y [ZMOD ↑(p*p)] := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast]
    exact hj
  have hvp := hm.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_right p p))
  exact Int.modEq_zero_iff_dvd.mp
    (hvp.symm.trans (Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hd)))

/-- One record per affine ratio. The point at infinity contributes twice
the value at ratio one. -/
abbrev covered (p l : ℕ) (xs : List Entry) : Prop :=
  xs.map Entry.t = List.range l ∧
    ∀ e ∈ xs, e.q = l ∧ valid p (e.t^p % e.q) e

def correction (p : ℕ) (xs : List Entry) (a : ℕ) : Prop :=
  ∃ e ∈ xs, ∃ n, fieldLog p e n ∧ (a = n ∨ e.t = 1 ∧ a = 2*n)

abbrev values (xs : List Entry) : List ℕ :=
  xs.flatMap fun e => if e.t = 1 then [e.E, 2*e.E] else [e.E]

theorem correction_iff {p l a : ℕ} {xs : List Entry} (hp : p.Prime) (hl : l.Prime)
    (hi : indicesOK p) (h : covered p l xs) : correction p xs a ↔ a ∈ values xs := by
  unfold values
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨e,he,n,hn,ha⟩
    obtain ⟨heq,hv⟩ := h.2 e he
    have he' : e.q.Prime := heq.symm ▸ hl
    rw [(fieldLog_iff hp hi hv he' _).mp hn] at ha
    refine ⟨e,he,?_⟩
    by_cases ht : e.t = 1 <;> simp [ht] at ha ⊢ <;> exact ha
  · rintro ⟨e,he,ha⟩
    obtain ⟨heq,hv⟩ := h.2 e he
    have he' : e.q.Prime := heq.symm ▸ hl
    refine ⟨e,he,e.E,(fieldLog_iff hp hi hv he' _).mpr rfl,?_⟩
    by_cases ht : e.t = 1 <;> simp [ht] at ha ⊢ <;> exact ha

def separates (p d h l : ℕ) (e : Entry) (u v : List Entry) : Prop :=
  p.Prime ∧ l.Prime ∧ 1+d = 2^h*l ∧
  e.q.Prime ∧ (e.t^p : ℤ) ≡ -(d : ℤ) [ZMOD e.q] ∧
  (∀ x y z : ℤ, x^p + d*y^p = e.q*z^p → (p : ℤ) ∣ y) ∧
  (∀ m, fieldLog p e m ↔ m = e.E) ∧ covered p 2 u ∧ covered p l v ∧
  ∀ m a b : ℕ, fieldLog p e m → correction p u a → correction p v b → (m+h*a+b)%p ≠ 0

theorem certify {p d h l : ℕ} {e : Entry} {u v : List Entry}
    (hp : p.Prime) (hl : l.Prime) (hd : 1+d = 2^h*l)
    (hq : e.q.Prime) (ht : (e.t^p : ℤ) ≡ -(d : ℤ) [ZMOD e.q])
    (hc : noFinite p d e.q) (hi : indicesOK p) (he : valid p (e.t^p % e.q) e)
    (hu : covered p 2 u) (hv : covered p l v)
    (hne : ∀ a ∈ values u, ∀ b ∈ values v, (e.E+h*a+b)%p ≠ 0) :
    separates p d h l e u v := by
  have hz := fieldLog_iff hp hi he hq
  refine ⟨hp,hl,hd,hq,ht,infinity hp hc,hz,hu,hv,?_⟩
  intro m a b hm ha hb
  rw [(hz _).mp hm]
  exact hne _ ((correction_iff hp (by decide) hi hu).mp ha)
    _ ((correction_iff hp hl hi hv).mp hb)

#print axioms infinity
#print axioms correction_iff
#print axioms certify

def rows13_2 : List Entry :=
  [⟨2,0,12,0,0⟩, ⟨2,1,12,8,1⟩]

theorem cover13_2 : covered 13 2 rows13_2 := by decide +kernel

#print axioms cover13_2

def rows13_3 : List Entry :=
  [⟨3,0,3,0,0⟩, ⟨3,1,3,4,2⟩, ⟨3,2,3,4,0⟩]

theorem cover13_3 : covered 13 3 rows13_3 := by decide +kernel

#print axioms cover13_3

def rows13_7 : List Entry :=
  [⟨7,0,12,0,0⟩, ⟨7,1,12,11,1⟩, ⟨7,2,12,6,0⟩, ⟨7,3,12,9,0⟩, ⟨7,4,12,3,0⟩, ⟨7,5,12,0,0⟩, ⟨7,6,12,11,0⟩]

theorem cover13_7 : covered 13 7 rows13_7 := by decide +kernel

#print axioms cover13_7

def rows17_2 : List Entry :=
  [⟨2,0,8,0,0⟩, ⟨2,1,8,15,1⟩]

theorem cover17_2 : covered 17 2 rows17_2 := by decide +kernel

#print axioms cover17_2

def rows17_3 : List Entry :=
  [⟨3,0,16,0,0⟩, ⟨3,1,16,5,1⟩, ⟨3,2,16,5,0⟩]

theorem cover17_3 : covered 17 3 rows17_3 := by decide +kernel

#print axioms cover17_3

def rows17_7 : List Entry :=
  [⟨7,0,16,0,0⟩, ⟨7,1,16,10,2⟩, ⟨7,2,16,11,0⟩, ⟨7,3,16,13,0⟩, ⟨7,4,16,9,0⟩, ⟨7,5,16,7,0⟩, ⟨7,6,16,10,0⟩]

theorem cover17_7 : covered 17 7 rows17_7 := by decide +kernel

#print axioms cover17_7

theorem gap13minus11 :
    separates 13 11 2 3 ⟨2027,2007,2,11,0⟩ rows13_2 rows13_3 := by
  refine certify ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ cover13_2 cover13_3 ?_
  all_goals decide +kernel

#print axioms gap13minus11

theorem gap13minus13 :
    separates 13 13 1 7 ⟨19,9,12,8,0⟩ rows13_2 rows13_7 := by
  refine certify ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ cover13_2 cover13_7 ?_
  all_goals decide +kernel

#print axioms gap13minus13

theorem gap17minus11 :
    separates 17 11 2 3 ⟨827,749,16,5,0⟩ rows17_2 rows17_3 := by
  refine certify ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ cover17_2 cover17_3 ?_
  all_goals decide +kernel

#print axioms gap17minus11

theorem gap17minus13 :
    separates 17 13 1 7 ⟨733,33,8,3,0⟩ rows17_2 rows17_7 := by
  refine certify ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ cover17_2 cover17_7 ?_
  all_goals decide +kernel

#print axioms gap17minus13

end TwoPrimeCorrections
