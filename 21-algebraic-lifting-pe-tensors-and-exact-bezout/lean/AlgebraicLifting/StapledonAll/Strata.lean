import AlgebraicLifting.StapledonAll.Layers

/-! The numerator during the first period of the central coordinate. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.StapledonAll
open Ehrhart HStar HStarV7 MixedVolume Finset Polynomial
open scoped Pointwise Classical


namespace Layer
variable {β ι : Type} [Fintype β] [Fintype ι] {l : ℕ} (L : Layer β ι l)

def rows (R : ℝ → Prop) : PowerSeries ℝ :=
  PowerSeries.mk fun t => (Nat.card (L.Slice R t) : ℝ)

def total : PowerSeries ℝ := PowerSeries.mk fun t => (Nat.card (L.Cell t) : ℝ)

omit [Fintype ι] in
theorem corner (R : ℝ → Prop) (h : R 0) :
    ∃ y : L.Box R, y.val.1.toNat = (univ.filter fun i => L.v i < 0).card := by
  let n : L.rim → ℕ := fun i => if L.v i < 0 then 1 else 0
  obtain ⟨w,ht,hc,hw⟩ := L.outer_shift n
  refine ⟨⟨w,?_,by rw [hc]; exact h,?_⟩,?_⟩
  · rw [hc]
    exact ⟨le_rfl,fun _ => L.up⟩
  · intro i hi
    rw [hw ⟨i,hi⟩]
    dsimp only [n]
    delta window
    rcases (L.good i).lt_or_gt with hl|hl
    · simp [side,hl]
    simp [side,hl,hl.not_gt]
  have he : ∑ i : L.rim, n i = (univ.filter fun i => L.v i < 0).card := by
    rw [card_filter]
    have h₁ : ∑ i : L.rim, n i =
        ∑ i ∈ univ.erase L.c, if L.v i < 0 then 1 else 0 :=
      (sum_subtype (p := fun i => i ≠ L.c) (univ.erase L.c) (fun _ => by simp)
        (fun i => if L.v i < 0 then (1:ℕ) else 0)).symm
    rw [h₁]
    exact sum_subset (erase_subset _ _) (fun i _ h => by
      have he : i = L.c := by simpa using h
      simp [he,L.up.not_gt])
  change w.1.toNat = _
  rw [ht,←Nat.cast_sum,Int.toNat_natCast,he]

theorem numerator_series (hd : 0 < Fintype.card ι) (R : ℝ → Prop)
    (hr : ∀ r, R r → r ≤ l) :
    ∃ a : ℝ[X], L.rows R * (1-PowerSeries.X) ^ Fintype.card ι = (a : PowerSeries ℝ) ∧
      (∀ k, ∃ n : ℕ, a.coeff k = n) ∧
      (R 0 → 1 ≤ a.coeff (univ.filter fun i => L.v i < 0).card) := by
  let _ := L.finite_box R hr
  let _ : Fintype (L.Box R) := Fintype.ofFinite _
  let a : ℝ[X] := ∑ y : L.Box R, X ^ y.val.1.toNat
  have hm : Fintype.card L.rim = Fintype.card ι := by
    change Fintype.card {i // ¬ i = L.c} = _
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq,L.F.size]
    omega
  let U := PowerSeries.invOneSubPow ℝ (Fintype.card ι)
  have h : L.rows R = (a : PowerSeries ℝ) * U.val := by
    ext t
    change PowerSeries.coeff t (PowerSeries.mk _) = PowerSeries.coeff t
      (Polynomial.coeToPowerSeries.ringHom (∑ y : L.Box R, (X : ℝ[X]) ^ y.val.1.toNat) * _)
    rw [PowerSeries.coeff_mk,L.split_card,Nat.cast_sum,map_sum,sum_mul,map_sum]
    apply sum_congr rfl
    intro y _
    rw [map_pow,show Polynomial.coeToPowerSeries.ringHom (X : ℝ[X]) = PowerSeries.X
      from Polynomial.coe_X]
    have hn := L.nonneg _ (L.box_sides R y)
    unfold U
    rw [←Nat.sub_add_cancel hd]
    exact (parts_series y.val.1 hn (hm.trans (Nat.sub_add_cancel hd).symm) t).symm
  have he (k : ℕ) : a.coeff k = ((univ.filter fun y : L.Box R => y.val.1.toNat = k).card : ℝ) := by
    simp [a,coeff_X_pow,eq_comm]
  refine ⟨a,?_,fun k => ⟨_,he k⟩,fun h₀ => ?_⟩
  · rw [h,mul_assoc,←PowerSeries.invOneSubPow_inv_eq_one_sub_pow,U.val_inv,mul_one]
  obtain ⟨y,hy⟩ := L.corner R h₀
  rw [he]
  exact_mod_cast card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩⟩

theorem separate (R T : ℝ → Prop) (h : ∀ r, 0 ≤ r → (R r ↔ ¬ T r)) :
    L.total = L.rows R + L.rows T := by
  ext t
  rw [total,rows,rows,map_add,PowerSeries.coeff_mk,PowerSeries.coeff_mk,PowerSeries.coeff_mk,
    ← Nat.cast_add]
  have he : L.Slice R t = {y : L.Cell t // ¬ T (L.u y.val L.c)} := by
    unfold Slice
    congr 1
    exact funext fun y => propext (h _ (y.property.2 L.c).1)
  rw [he,add_comm]
  unfold Slice
  rw [←Nat.card_sum]
  exact congrArg Nat.cast (Nat.card_congr (Equiv.sumCompl _).symm)

omit [Fintype ι] in
theorem shift_center (w : Grid ι) (hw : w.1 = l) (hu : ∀ i, L.u w i = if i = L.c then (l:ℝ) else 0)
    (t : ℕ) : Nat.card (L.Slice (fun r => (l:ℝ) ≤ r) t) =
      if l ≤ t then Nat.card (L.Cell (t-l)) else 0 := by
  have add (x : Grid ι) (i : β) : L.u (x+w) i = L.u x i + L.u w i := by simp [u]
  have sub (x : Grid ι) (i : β) : L.u (x-w) i = L.u x i - L.u w i := by simp [u]
  have hs (x : L.Slice (fun r => (l:ℝ) ≤ r) t) :
      ∀ i, side (L.v i) (L.u (x.val.val-w) i) := by
    intro i
    rw [sub,hu]
    by_cases hi : i = L.c
    · subst i; rw [ite_eq_left rfl]; exact ⟨sub_nonneg.mpr x.property,fun _ => L.up⟩
    rw [ite_eq_right hi,sub_zero]
    exact x.val.property.2 i
  split
  · rename_i h
    let f : L.Cell (t-l) → L.Slice (fun r => (l:ℝ) ≤ r) t := fun x =>
      ⟨⟨x.val+w,by rw [Prod.fst_add,x.property.1,hw,Int.natCast_sub h,sub_add_cancel],by
        intro i
        rw [add,hu]
        by_cases hi : i = L.c
        · subst i
          rw [ite_eq_left rfl]
          exact ⟨add_nonneg (x.property.2 _).1 (Nat.cast_nonneg _),fun _ => L.up⟩
        rw [ite_eq_right hi,add_zero]
        exact x.property.2 _⟩,by rw [add,hu,ite_eq_left rfl]; exact le_add_of_nonneg_left (x.property.2 _).1⟩
    symm
    apply Nat.card_eq_of_bijective f
    constructor
    · exact fun _ _ he => Subtype.ext (add_right_cancel (congrArg (fun y => y.val.val) he))
    exact fun y => ⟨⟨y.val.val-w,by rw [Prod.fst_sub,hw,y.val.property.1,Int.natCast_sub h],
      hs y⟩,Subtype.ext (Subtype.ext (sub_add_cancel _ _))⟩
  rename_i h
  have : IsEmpty (L.Slice (fun r => (l:ℝ) ≤ r) t) := by
    refine ⟨fun x => ?_⟩
    have hn := L.nonneg _ (hs x)
    rw [Prod.fst_sub,hw,x.val.property.1] at hn
    omega
  simp

omit [Fintype ι] in
theorem shift_series (w : Grid ι) (hw : w.1 = l) (hu : ∀ i, L.u w i = if i = L.c then (l:ℝ) else 0) :
    L.rows (fun r => (l:ℝ) ≤ r) = PowerSeries.X ^ l * L.total := by
  ext t
  rw [rows,PowerSeries.coeff_mk,L.shift_center w hw hu,PowerSeries.coeff_X_pow_mul',total,
    PowerSeries.coeff_mk]
  split <;> simp

end Layer
end AlgebraicLifting.StapledonAll
