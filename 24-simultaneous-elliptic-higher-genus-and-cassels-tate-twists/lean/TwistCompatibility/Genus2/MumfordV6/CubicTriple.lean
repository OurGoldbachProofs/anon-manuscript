import TwistCompatibility.Genus2.MumfordV6.CubicCharts

noncomputable section
namespace TwistCompatibility.Genus2.MumfordV6.Tree
open PadicGeneral PadicGeneral.Mumford Elliptic.Odd Module
local notation "SC" => Elliptic.Odd.Class
local notation "F" => ZMod 2

variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {d x : ℚ_[p]} {w : SC × SC}

namespace SplitTriple

theorem small_value (hp : p ≠ 2) (hx : interior r x) (j : Fin 5) (hj : 3 ≤ j.val) :
    entry r d j = cl d + cl (x+r 0-r j) := by
  rw [entry,show x+r 0-r j = x-(r j-r 0) by ring,small_left (x:=x) (y:=r j-r 0) hp
    (by rw [norm_sub_rev]; exact hx j hj),neg_sub]

theorem constant_value (hp : p ≠ 2) (hs : separated r) (hx : ¬interior r x)
    (t : chart d (r 3-r 0) (r 4-r 0) x w) (i : Fin 5) (hi : i.val < 3) :
    w.1 = cl d + cl (x+r 0-r i) := by
  have h := far hs hx i hi
  rw [show x+r 0-r i = x-(r i-r 0) by ring,dominates hp h]
  exact t.1 (norm_pos_iff.mp ((norm_nonneg _).trans_lt h))

theorem translated {i : Fin 5} {u : SC} (h : x ≠ r i-r 0 → u = cl d + cl (x-(r i-r 0)))
    (hx : x+r 0 ≠ r i) : u = cl d + cl (x+r 0-r i) := by
  rw [show x+r 0-r i = x-(r i-r 0) by ring]
  exact h (fun e => hx (by rw [e,sub_add_cancel]))

theorem corrected (hr : Function.Injective r) (hd : d ≠ 0) {u : SC} {z : ℚ_[p]}
    (he : u = cl (lead r d) + cl z) :
    u + (entry r d 3 + entry r d 4) = cl d + cl z := by
  rw [he,lead_class hr hd,add_right_comm (cl d) _ (cl z),add_assoc,twice,add_zero]

theorem inner_factors (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0)
    (hx : interior r x) (t : chart (lead r d) (r 1-r 0) (r 2-r 0) x w) :
    Factors r d (x+r 0) (innerRow (entry r d 3) (entry r d 4) w) := by
  refine ⟨inner_trace _ _ _,fun i hi => ?_⟩
  fin_cases i
  · change x+r 0 ≠ r 0 at hi
    rw [show (⟨0,by decide⟩:Fin 5) = 0 by rfl,add_sub_cancel_right]
    exact corrected hr hd (t.1 (by simpa using hi))
  · exact corrected hr hd (translated (i:=1) t.2.1 hi)
  · exact corrected hr hd (translated (i:=2) t.2.2 hi)
  · exact small_value hp hx 3 (by decide)
  exact small_value hp hx 4 (by decide)

theorem outer_factors (hp : p ≠ 2) (hs : separated r) (hx : ¬interior r x)
    (t : chart d (r 3-r 0) (r 4-r 0) x w) : Factors r d (x+r 0) (outerRow w) := by
  refine ⟨outer_trace _,fun i hi => ?_⟩
  fin_cases i
  · exact constant_value hp hs hx t 0 (by decide)
  · exact constant_value hp hs hx t 1 (by decide)
  · exact constant_value hp hs hx t 2 (by decide)
  · exact translated (i:=3) t.2.1 hi
  exact translated (i:=4) t.2.2 hi

def innerSet (r : Fin 5 → ℚ_[p]) (d : ℚ_[p]) :=
  cubic (lead r d * (r 1-r 0)) (lead r d * (r 2-r 0)) \ {0}

def outerSet (r : Fin 5 → ℚ_[p]) (d : ℚ_[p]) :=
  cubic (d * (r 3-r 0)) (d * (r 4-r 0)) \ {(entry r d 3 + entry r d 4,entry r d 3)}

theorem inner_mem (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0) (hs : separated r)
    (hm : w ∈ innerSet r d) : innerRow (entry r d 3) (entry r d 4) w ∈ image r d := by
  obtain ⟨x,t⟩ := affine (lead_ne hr hd) (h:=r 1-r 0) (k:=r 2-r 0) hm.1 hm.2
  exact Submodule.subset_span ((rows_iff hp).mpr
    ⟨_,inner_factors hp hr hd (inside hp hs hm.2 t) t⟩)

theorem outer_mem (hp : p ≠ 2) (hd : d ≠ 0) (hs : separated r)
    (hm : w ∈ outerSet r d) : outerRow w ∈ image r d := by
  by_cases hw : w = 0
  · rw [hw,show outerRow 0 = 0 by ext i <;> fin_cases i <;> simp [outerRow]]
    exact Submodule.zero_mem _
  obtain ⟨x,t⟩ := affine hd (h:=r 3-r 0) (k:=r 4-r 0) hm.1 hw
  exact Submodule.subset_span ((rows_iff hp).mpr
    ⟨_,outer_factors hp hs (outside hp hm.2 t) t⟩)

def combine (a b : SC) (z : (SC × SC) × SC × SC) := innerRow a b z.1 + outerRow z.2

theorem injective (a b : SC) : Function.Injective (combine a b) := by
  rintro ⟨u,v⟩ ⟨x,y⟩ he
  change innerRow a b u + outerRow v = innerRow a b x + outerRow y at he
  have h₃ := congrFun he 3
  have h₄ := congrFun he 4
  change a+v.2 = a+y.2 at h₃
  change b+(v.1+v.2) = b+(y.1+y.2) at h₄
  have h : v.2 = y.2 := add_left_cancel h₃
  rw [h] at h₄
  have hy : v = y := Prod.ext (add_right_cancel (add_left_cancel h₄)) h
  subst y
  have hi := add_right_cancel he
  have hu : u = x := Prod.ext
    (add_right_cancel (show u.1+(a+b) = x.1+(a+b) from congrFun hi 0))
    (add_right_cancel (show u.2+(a+b) = x.2+(a+b) from congrFun hi 1))
  rw [hu]

theorem three_rows (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0)
    (i j : Fin 5) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) (u : SC × SC) :
    3 ≤ (cubic (d * (r i-r 0)) (d * (r j-r 0)) \ {u}).ncard := by
  have hs : Elliptic.Odd.Distinct (d * (r i-r 0)) (d * (r j-r 0)) :=
    ⟨mul_ne_zero hd (sub_ne_zero.mpr (hr.ne hi)),mul_ne_zero hd (sub_ne_zero.mpr (hr.ne hj)),
      fun e => hij (hr (by have := mul_left_cancel₀ hd e; simpa using this))⟩
  exact (Nat.sub_le_sub_right (cubic_four hp hs) 1).trans
    (Set.pred_ncard_le_ncard_sdiff_singleton _ u)

theorem nine (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0) (hs : separated r) :
    9 ≤ (image r d : Set Five).ncard := by
  have hi : 3 ≤ (innerSet r d).ncard :=
    three_rows hp hr (lead_ne hr hd) 1 2 (by decide) (by decide) (by decide) _
  have ho : 3 ≤ (outerSet r d).ncard :=
    three_rows hp hr hd 3 4 (by decide) (by decide) (by decide) _
  have he := Nat.mul_le_mul hi ho
  rw [← Set.ncard_prod,← Set.ncard_image_of_injective _
    (injective (entry r d 3) (entry r d 4))] at he
  refine he.trans (Set.ncard_le_ncard ?_)
  rintro _ ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
  exact Submodule.add_mem _ (inner_mem hp hr hd hs hu) (outer_mem hp hd hs hv)

end SplitTriple

/-- Three isolated roots give two cubic charts. In each chart we need
at most one exception. Their nine pairwise sums force rank four. -/
theorem triple (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0)
    (h : ∀ i : Fin 5, i.val < 3 → ∀ j : Fin 5, 3 ≤ j.val → ‖r i-r 0‖ < ‖r 0-r j‖) :
    4 ≤ finrank (ZMod 2) (image r d) := by
  have he := SplitTriple.nine hp hr hd h
  rw [← Nat.card_coe_set_eq] at he
  change 9 ≤ Nat.card (image r d) at he
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod] at he
  by_contra! ht
  have ha := Nat.pow_le_pow_right (by decide : 0 < 2) (show finrank F (image r d) ≤ 3 by omega)
  omega

end TwistCompatibility.Genus2.MumfordV6.Tree
