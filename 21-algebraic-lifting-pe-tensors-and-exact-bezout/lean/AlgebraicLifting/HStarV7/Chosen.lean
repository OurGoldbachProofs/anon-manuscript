import AlgebraicLifting.HStarV7.Mesh

/-! Integral coordinates on marked rays are unchanged by taking remainders
in the box. Their series therefore has the same denominator. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStarV7

open Ehrhart HStar MixedVolume Finset Polynomial
open scoped Pointwise

open scoped Classical

variable {β ι : Type} [Fintype β] [Fintype ι] (F : Frame β ι) (m : β → Prop) (q : Space ι)

abbrev chosen := {y : F.Box (F.coord q) // admissible m (F.coord (castGrid y.val))}

def chosenPoly : ℝ[X] := ∑ y : chosen F m q, X ^ y.val.val.1.toNat

def chosenSlice (t : ℕ) := {x : F.Slice (F.coord q) t //
  admissible m (F.coord (castGrid x.val))}

omit [Fintype ι] in
theorem shift_admissible (x : Grid ι) (n : β → ℕ) :
    admissible m (F.coord (castGrid (x + F.shift n))) ↔
    admissible m (F.coord (castGrid x)) := by
  simp only [admissible,map_add,F.shift_coord,Pi.add_apply]
  constructor
  · intro h i hi
    obtain ⟨a,ha⟩ := h i hi
    exact ⟨a - n i,by rw [Int.cast_sub,Int.cast_natCast,←ha,add_sub_cancel_right]⟩
  intro h i hi
  obtain ⟨a,ha⟩ := h i hi
  exact ⟨a + n i,by rw [Int.cast_add,Int.cast_natCast,ha]⟩

variable {q}

theorem chosen_slice_card (hg : ∀ i, F.coord q i ≠ 0) (t : ℕ) :
    Nat.card (chosenSlice F m q t) =
      ∑ y : chosen F m q, Nat.card (Parts β ((t : ℤ) - y.val.val.1)) := by
  let f : (Σ y : chosen F m q, Parts β ((t : ℤ) - y.val.val.1)) → chosenSlice F m q t :=
    fun ⟨y,n⟩ => ⟨⟨y.val.val + F.shift n.val,by
      change y.val.val.1 + ∑ i, (n.val i : ℤ) = t
      rw [n.property,add_sub_cancel]
    ,by
      intro i
      rw [map_add,map_add,F.shift_coord,Pi.add_apply]
      have hy := (y.val.property i).1
      exact ⟨add_nonneg hy.1 (Nat.cast_nonneg _),fun h => hy.2
        (le_antisymm (by linarith [Nat.cast_nonneg (α := ℝ) (n.val i)]) hy.1)⟩⟩,
        (shift_admissible F m _ _).mpr y.property⟩
  rw [← Nat.card_sigma]
  symm
  apply Nat.card_eq_of_bijective f
  constructor
  · rintro ⟨y,n⟩ ⟨z,o⟩ he
    have he' : y.val.val + F.shift n.val = z.val.val + F.shift o.val :=
      congrArg (fun x => x.val.val) he
    have hno : n.val = o.val := by
      funext i
      have h := congrArg (fun x => F.coord (castGrid x) i) he'
      simp only [map_add,F.shift_coord,Pi.add_apply] at h
      exact (y.val.property i).unique (z.val.property i) h
    have hyz : y = z := Subtype.ext (Subtype.ext
      (add_right_cancel (by rw [hno] at he'; exact he')))
    subst z
    rw [show n = o from Subtype.ext hno]
  rintro ⟨⟨x,ht,hx⟩,ha⟩
  choose n hn using fun i => window.peel (hg i) (hx i)
  let y : chosen F m q := ⟨⟨x - F.shift n,fun i => by
    rw [map_sub,map_sub,F.shift_coord,Pi.sub_apply]
    exact hn i⟩,(shift_admissible F m _ n).mp (by
      change admissible m (F.coord (castGrid (x - F.shift n + F.shift n)))
      rw [sub_add_cancel]
      exact ha)⟩
  have h : ∑ i, (n i : ℤ) = t - y.val.val.1 := by
    change ∑ i, (n i : ℤ) = t - (x.1 - ∑ i, (n i : ℤ))
    rw [ht,sub_sub_cancel]
  exact ⟨⟨y,⟨n,h⟩⟩,Subtype.ext (Subtype.ext (sub_add_cancel _ _))⟩



theorem chosen_series (hg : ∀ i, F.coord q i ≠ 0) :
    PowerSeries.mk (fun t => (Nat.card (chosenSlice F m q t) : ℝ)) *
      (1 - PowerSeries.X) ^ (Fintype.card ι + 1) = (chosenPoly F m q : PowerSeries ℝ) := by
  let U := PowerSeries.invOneSubPow ℝ (Fintype.card ι + 1)
  have h : PowerSeries.mk (fun t => (Nat.card (chosenSlice F m q t) : ℝ)) =
      (chosenPoly F m q : PowerSeries ℝ) * U.val := by
    ext t
    change _ = PowerSeries.coeff t (Polynomial.coeToPowerSeries.ringHom
      (∑ y : chosen F m q, (X : ℝ[X]) ^ y.val.val.1.toNat) * _)
    rw [PowerSeries.coeff_mk,chosen_slice_card F m hg,Nat.cast_sum,map_sum,sum_mul,map_sum]
    apply sum_congr rfl
    intro y _
    rw [map_pow,show Polynomial.coeToPowerSeries.ringHom (X : ℝ[X]) = PowerSeries.X
      from Polynomial.coe_X]
    exact (parts_series y.val.val.1 (F.box_nonneg y.val) F.size t).symm
  rw [h,mul_assoc,← PowerSeries.invOneSubPow_inv_eq_one_sub_pow,U.val_inv,mul_one]

theorem chosen_coeff (q : Space ι) (k : ℕ) :
    (chosenPoly F m q).coeff k = (special F m q k : ℝ) := by
  let e : markedBox F m q k ≃ {y : chosen F m q // y.val.val.1.toNat = k} :=
    ⟨fun y => ⟨⟨y.val,y.property.1⟩,y.property.2⟩,
     fun y => ⟨y.val.val,y.val.property,y.property⟩,fun _ => rfl,fun _ => rfl⟩
  rw [special,Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter,
    Nat.cast_sum,chosenPoly,finsetSum_coeff]
  exact sum_congr rfl fun i _ => by simp [coeff_X_pow,eq_comm]

theorem chosen_le (q : Space ι) (k : ℕ) :
    (special F m q k : ℝ) ≤ (F.numerator (F.coord q)).coeff k := by
  rw [←chosen_coeff,chosenPoly,Frame.numerator,finsetSum_coeff,finsetSum_coeff]
  let S := univ.filter fun y : F.Box (F.coord q) => admissible m (F.coord (castGrid y.val))
  rw [show (∑ y : chosen F m q, ((X : ℝ[X]) ^ y.val.val.1.toNat).coeff k) =
      ∑ y ∈ S, ((X : ℝ[X]) ^ y.val.1.toNat).coeff k from
    (sum_subtype (p := fun y : F.Box (F.coord q) => admissible m (F.coord (castGrid y.val)))
      S (fun _ => by simp [S]) (fun y => ((X : ℝ[X]) ^ y.val.1.toNat).coeff k)).symm]
  refine sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => ?_)
  rw [coeff_X_pow]
  split <;> norm_num

end AlgebraicLifting.HStarV7
