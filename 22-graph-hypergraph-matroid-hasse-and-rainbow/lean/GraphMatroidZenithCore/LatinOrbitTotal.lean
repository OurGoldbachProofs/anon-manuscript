import GraphMatroidZenithCore.LatinDuo

/-! Joint rotation of the two marked columns and both boards. -/

noncomputable section
namespace GraphMatroidZenith
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem latinRows_move (s : ℤ) (p : ℕ) (r c : Equiv.Perm ι) (a : ι) (A : LatinBoard ι) :
    latinRowsWeight s p (r a) (latinRename r c A) = latinRowsWeight s p a A := by
  unfold latinRowsWeight
  rw [← Equiv.prod_comp r]
  apply prod_congr rfl
  intro i _
  have h : latinDeg (latinRename r c A) (r i) = latinDeg A i := by
    simp only [latinDeg,latinRename_apply,Equiv.symm_apply_apply]
    exact Equiv.sum_comp c.symm (fun j => A (i,j))
  simp only [latinRowBin,latinHere,h,r.injective.eq_iff]

theorem latinCols_move (s : ℤ) (p : ℕ) (r c : Equiv.Perm ι) (b d : ι) (B : LatinBoard ι) :
    latinColsWeight s p (c b) (c d) (c b) (latinRename r c B) =
      latinColsWeight s p b d b B := by
  unfold latinColsWeight
  rw [← Equiv.prod_comp c]
  apply prod_congr rfl
  intro j _
  have h : latinCol (latinRename r c B) (c j) = latinCol B j := by
    simp only [latinCol,latinRename_apply,Equiv.symm_apply_apply]
    exact Equiv.sum_comp r.symm (fun i => B (i,j))
  simp only [latinColBin,latinHere,h,c.injective.eq_iff]

variable {p k m q : ℕ} [Fact p.Prime]
local notation "I" => LatinIndex p k m

def latinMoveDuo (g : LongRot p k) (y : LatinDuo I) : LatinDuo I :=
  (latinMove m g.2 y.1,latinMove m g.2 y.2.1,latinAct g y.2.2)

theorem latinMoveDuo_zero (y : LatinDuo I) : latinMoveDuo 0 y = y := by
  simp only [latinMoveDuo,Prod.snd_zero,latinMove_zero,Equiv.Perm.one_apply,latinAct_zero]

theorem latinMoveDuo_add (g h : LongRot p k) (y : LatinDuo I) :
    latinMoveDuo (g+h) y = latinMoveDuo g (latinMoveDuo h y) := by
  simp only [latinMoveDuo,Prod.snd_add,latinMove_add,Equiv.Perm.mul_apply,latinAct_add]

theorem latinDuo_rename (g : LongRot p k) (y : LatinDuo I) :
    latinDuoBoard (latinMoveDuo g y) =
      latinRename (latinMove m g.1) (latinMove m g.2) (latinDuoBoard y) := by
  ext ⟨i,j⟩
  simp only [latinDuoBoard,latinMoveDuo,latinAct,latinShift,Finsupp.add_apply,latinRename_apply]

theorem latinDuo_invariant (hp : 5 ≤ p) (i : Fin m) (g : LongRot p k) (y : LatinDuo I) :
    latinDuoWeight p q (Sum.inr i) (latinMoveDuo g y) = latinDuoWeight p q (Sum.inr i) y := by
  classical
  let a : I := Sum.inr i
  let u := latinMove m g.1
  let c := latinMove m g.2
  let x := y.2.2.val
  have hu : u.sign = 1 := latinMove_sign hp _
  have hc : c.sign = 1 := latinMove_sign hp _
  have he : latinSwitched p (u a) (c y.1) (c y.2.1) (latinShift u c x) =
      latinSwitched p a y.1 y.2.1 x := by
    simp only [latinSwitched,latinPack,latinShift,latinRows_move,latinCols_move,
      latinMatrix_adj_rename,hu,hc,Units.val_one,one_mul]
  simp only [latinDuoWeight,latinMoveDuo,latinAct]
  have hh : LatinRegular q (latinShift u c x).2.2 ↔ LatinRegular q x.2.2 :=
    latinRegular_rename_iff _ _ _ _
  exact if_congr hh (congrArg ((p : ℤ)^2 * ·) he) rfl

def latinPairExpansion (i : Fin m) (hp : 5 ≤ p) (hk : 0 < k) (hm : m < p)
    (hc : Fintype.card I = 2*p+q) : LatinExpansion (Sum.inr i : I) 1 0 0 (latinDPoly p I ^ 2) := by
  refine {
    X := LatinDuo I
    board := latinDuoBoard
    weight := latinDuoWeight p q (Sum.inr i)
    act := latinMoveDuo
    zero := latinMoveDuo_zero
    add := latinMoveDuo_add
    renamed := latinDuo_rename
    invariant := latinDuo_invariant hp i
    agrees := latinDuo_series (by omega) hc _
    ordinary := ?_
    moving := ?_
    charged := ?_ }
  · rintro ⟨u,v,x⟩
    unfold latinDuoWeight
    split
    next hr =>
      change (p : ℤ)^(2+1) ∣ _
      rw [pow_succ]
      exact mul_dvd_mul_left _ (latinExtremeCost hp hc x.property hr _ _ _)
    next => exact dvd_zero _
  · rintro ⟨u,v,x⟩ g hx hg C hC hf hd
    obtain ⟨hu,hx'⟩ := Prod.mk.inj hx
    obtain ⟨hv,hx''⟩ := Prod.mk.inj hx'
    obtain ⟨hA,hB,_⟩ := latinFixed_act hx''
    unfold latinDuoWeight
    split
    next hr =>
      have he : latinFullCost m 1 0 0 = 2+2 := by simp [latinFullCost]
      rw [he,pow_add]
      exact mul_dvd_mul_left _
        (latinSwitched_moving hp hk hm (Nat.zero_lt_of_lt i.isLt) hc x.property hr hA hB
          (a := Sum.inr i) rfl hu hv hg hC hf hd)
    next => exact dvd_zero _
  · rintro ⟨u,v,x⟩ g hx b hb
    obtain ⟨hu,hx'⟩ := Prod.mk.inj hx
    obtain ⟨hv,hx''⟩ := Prod.mk.inj hx'
    obtain ⟨hA,hB,_⟩ := latinFixed_act hx''
    rw [pow_zero,one_mul,pow_add]
    unfold latinDuoWeight
    split
    next hr =>
      exact mul_dvd_mul_left _
        (latinSwitched_charge hp hc x.property hr hA hB (a := Sum.inr i) rfl hu hv hb)
    next => exact dvd_zero _

end GraphMatroidZenith
