import GraphMatroidZenithCore.LatinSliceCost

/-! Uniform p^5 divisibility for the entire two-vector and three-vector slices. -/

noncomputable section
namespace GraphMatroidZenith
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def sliceMask (same : Bool) (b d : ι) : ℤ :=
  if decide (b = d) = same then 1 else 0

def latinChartCoeff (p m h t : ℕ) (a : ι) (same : Bool) :=
  ∑ b, ∑ d, sliceMask same b d *
    ∑ C ∈ (latinAll ι).image (fun x => x.2.2),
      latinPower ℤ m C * latinChartTerm p h t a b d C

theorem latinChart_collect (p m h t : ℕ) (a b d : ι) :
    (∑ C ∈ (latinAll ι).image (fun x => x.2.2),
      latinPower ℤ m C * latinChartTerm p h t a b d C) =
    ∑ x : ↥(latinAll ι), latinPower ℤ m x.val.2.2 * sliceWeight p h t a b d x.val := by
  refine Eq.trans ?_ (sum_attach (latinAll ι) (fun x =>
    latinPower ℤ m x.2.2 * sliceWeight p h t a b d x)).symm
  let S := (latinAll ι).image fun x => x.2.2
  have hr : ∀ x ∈ latinAll ι, x.2.2 ∈ S := fun x hx => mem_image_of_mem _ hx
  conv_rhs => rw [← sum_fiberwise_of_maps_to (g := fun x => x.2.2) hr]
  refine sum_congr rfl fun C _ => ?_
  rw [latinChart_swap,Finset.mul_sum]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

theorem slice_move (p h t : ℕ) (r c : Equiv.Perm ι) (hrc : (r.sign : ℤ) * (c.sign : ℤ) = 1)
    (a b d : ι) (x : LatinTriple ι) :
    sliceWeight p h t (r a) (c b) (c d) (latinShift r c x) = sliceWeight p h t a b d x := by
  have hw : sliceRows p h (r a) (latinRename r c x.1) = sliceRows p h a x.1 := by
    unfold sliceRows
    rw [← Equiv.prod_comp r]
    refine prod_congr rfl fun i _ => ?_
    have he : latinDeg (latinRename r c x.1) (r i) = latinDeg x.1 i := by
      simp only [latinDeg,latinRename_apply,Equiv.symm_apply_apply]
      exact Equiv.sum_comp c.symm (fun j => x.1 (i,j))
    simp only [he,sliceDegree,latinHere,r.injective.eq_iff]
  have hv : sliceCols p t (c b) (c d) (latinRename r c x.2.1) = sliceCols p t b d x.2.1 := by
    unfold sliceCols
    rw [← Equiv.prod_comp c]
    refine prod_congr rfl fun j _ => ?_
    have he : latinCol (latinRename r c x.2.1) (c j) = latinCol x.2.1 j := by
      simp only [latinCol,latinRename_apply,Equiv.symm_apply_apply]
      exact Equiv.sum_comp r.symm (fun i => x.2.1 (i,j))
    simp only [he,sliceDegree,latinHere,c.injective.eq_iff]
  simp only [sliceWeight,latinShift,latinMatrix_adj_rename,hrc,one_mul,hw,hv]

variable {p m : ℕ} [Fact p.Prime]
local notation "I" => LatinIndex p 2 m

abbrev SlicePoint (p m : ℕ) [Fact p.Prime] :=
  LatinIndex p 2 m × LatinIndex p 2 m × ↥(latinAll (LatinIndex p 2 m))

def sliceMove (g : LongRot p 2) (y : SlicePoint p m) : SlicePoint p m :=
  (latinMove m g.2 y.1, latinMove m g.2 y.2.1, latinAct g y.2.2)

def sliceAt (i : Fin m) (h t : ℕ) (same : Bool) (y : SlicePoint p m) :=
  sliceMask same y.1 y.2.1 * (latinPower ℤ m y.2.2.val.2.2 *
    sliceWeight p h t (Sum.inr i) y.1 y.2.1 y.2.2.val)

theorem sliceRegular {x : ↥(latinAll I)} (hn : latinPower ℤ m x.val.2.2 ≠ 0) :
    LatinRegular m x.val.2.2 := by
  have hs := latinTriple_small ((latinAll_mem _).mp x.property)
  exact latinPower_regular (fun e => by specialize hs e; omega) hn

theorem sliceOrbit (hp : 5 ≤ p) (hm : m < p) (hm' : 2 ≤ m)
    (i : Fin m) (h t : ℕ) (same : Bool) :
    (p : ℤ)^5 ∣ ∑ y : SlicePoint p m, sliceAt i h t same y := by
  apply longOrbitSum sliceMove _ 1
  · intro x
    simp only [sliceMove,Prod.snd_zero,latinMove_zero,Equiv.Perm.one_apply,latinAct_zero]
  · intro g l x
    simp only [sliceMove,Prod.snd_add,latinMove_add,Equiv.Perm.mul_apply,latinAct_add]
  · rintro g ⟨b,d,x⟩
    have hw := slice_move p h t (latinMove m g.1) (latinMove m g.2)
      (by simp [latinMove_sign hp]) (Sum.inr i) b d x.val
    change sliceWeight p h t (Sum.inr i) _ _ _ = _ at hw
    simp only [sliceAt,sliceMove,sliceMask,Equiv.apply_eq_iff_eq,latinAct]
    rw [hw]
    simp only [latinShift,latinPower_rename,latinMove_sign hp,Units.val_one,one_mul,one_pow]
  · rintro ⟨b,d,x⟩
    by_cases hn : latinPower ℤ m x.val.2.2 = 0
    · simp [sliceAt,hn]
    rw [pow_one]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (sliceCost_one hp latinIndex_card x.property (sliceRegular (x := x) hn)
        (Sum.inr i) b d) _) _
  · rintro ⟨b,d,x⟩ g hx hg
    have hb := (Prod.mk.inj hx).1
    obtain ⟨hd,he⟩ := Prod.mk.inj (Prod.mk.inj hx).2
    by_cases hn : latinPower ℤ m x.val.2.2 = 0
    · simp [sliceAt,hn]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (sliceCost_fixed hp hm hm' hg he (sliceRegular (x := x) hn)
        (a := Sum.inr i) rfl hb hd) _) _
  · rintro ⟨b,d,x⟩ g hx hg hz
    have he : latinAct g x = x := (Prod.mk.inj (Prod.mk.inj hx).2).2
    by_cases hn : latinPower ℤ m x.val.2.2 = 0
    · simp [sliceAt,hn]
    obtain ⟨j,hj⟩ := (latinActive (latinFixed_act he).2.2
      (sliceRegular (x := x) hn) hm (by omega) hg).1
    exact (hj (by rw [hz]; rfl)).elim

theorem latinChart_five (hp : 5 ≤ p) (hm : m < p) (hm' : 2 ≤ m)
    (i : Fin m) (h t : ℕ) (same : Bool) :
    (p : ℤ)^5 ∣ latinChartCoeff p m h t (Sum.inr i : I) same := by
  have hx := sliceOrbit hp hm hm' i h t same
  simp only [Fintype.sum_prod_type,sliceAt] at hx
  unfold latinChartCoeff
  simp_rw [latinChart_collect,Finset.mul_sum]
  exact hx

end GraphMatroidZenith
