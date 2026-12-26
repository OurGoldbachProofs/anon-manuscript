import GraphMatroidZenithCore.LatinPaint
import GraphMatroidZenithCore.LatinCofactor

namespace GraphMatroidZenith
open Finset
noncomputable section

variable {p k m r : ℕ} [Fact p.Prime]
local notation "I" => LatinIndex p k m

def latinCarry (g : LongRot p k) (z : LatinPaint I r) : LatinPaint I r :=
  ⟨(latinShift (latinMove m g.1) (latinMove m g.2) z.val.1,
      fun t => latinRename (latinMove m g.1) (latinMove m g.2) (z.val.2 t)),
    latinShift_mem _ _ _ z.property.1,by
      ext ⟨i,j⟩
      simp only [Finsupp.finsetSum_apply,latinShift,latinRename_apply,← z.property.2]⟩

theorem latinCarry_zero (z : LatinPaint I r) : latinCarry 0 z = z := by
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg Subtype.val (latinAct_zero ⟨_,z.property.1⟩)
  · funext t
    simp only [latinCarry,Prod.fst_zero,Prod.snd_zero,latinMove_zero]
    ext ⟨i,j⟩
    rfl

theorem latinCarry_add (g h : LongRot p k) (z : LatinPaint I r) :
    latinCarry (g+h) z = latinCarry g (latinCarry h z) := by
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg Subtype.val (latinAct_add g h ⟨_,z.property.1⟩)
  · funext t
    simp only [latinCarry,Prod.fst_add,Prod.snd_add,latinMove_add]
    ext ⟨i,j⟩
    rfl

theorem latinPieces_move (hp : 5 ≤ p) (g : LongRot p k) (z : LatinPaint I r) :
    latinPieces p m (latinCarry g z).val.2 = latinPieces p m z.val.2 := by
  simp only [latinPieces,latinCarry,latinPower_rename,latinMove_sign hp,
    Units.val_one,one_mul,one_pow]

theorem latinFixed_paint {z : LatinPaint I r} {g : LongRot p k}
    (h : latinCarry g z = z) : LatinFixed g z.val.1.1 ∧ LatinFixed g z.val.1.2.1 ∧
      ∀ i, LatinFixed g (z.val.2 i) := by
  have hh := Prod.mk.inj (congrArg Subtype.val h)
  exact ⟨latinFixed_of_rename (Prod.mk.inj hh.1).1,
    latinFixed_of_rename (Prod.mk.inj (Prod.mk.inj hh.1).2).1,
    fun i => latinFixed_of_rename (congrFun hh.2 i)⟩

def latinStill (v : LongStep p k) := univ.filter (fun b => v b = 0)

def latinRowsStill (m : ℕ) (v : LongStep p k) :=
  univ.filter (fun i : LatinIndex p k m => latinMove m v i = i)

theorem latinStill_size (v : LongStep p k) :
    #(latinRowsStill m v) = #(latinStill v)*p + m := by
  unfold latinRowsStill latinStill
  simp only [card_filter]
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [latinMove,ZMod.card,Finset.sum_mul,ite_mul,-sum_boole]

theorem latinStill_count {g : LongRot p k} {C : LatinBoard I}
    (hm : m < p) (hm' : 0 < m) (h : LatinFixed g C) (hr : LatinRegular m C) :
    #(latinRowsStill m g.1) = #(latinRowsStill m g.2) := by
  apply Nat.mul_right_cancel hm'
  have hrow (i : I) (hi : i ∈ latinRowsStill m g.1) :
      ∑ j ∈ latinRowsStill m g.2, C (i,j) = m := by
    conv_rhs => rw [← hr.row i]
    apply sum_subset (subset_univ _)
    rintro (⟨b,y⟩|j) _ hj
    · have hb : g.2 b ≠ 0 := by
        intro hb
        exact hj (mem_filter.mpr ⟨mem_univ _,by simp [latinMove,hb]⟩)
      exact latinShort h hr hm (mem_filter.mp hi).2 hb y
    · exact (hj (mem_filter.mpr ⟨mem_univ _,rfl⟩)).elim
  have hcol (j : I) (hj : j ∈ latinRowsStill m g.2) :
      ∑ i ∈ latinRowsStill m g.1, C (i,j) = m := by
    conv_rhs => rw [← hr.col j]
    apply sum_subset (subset_univ _)
    rintro (⟨b,y⟩|i) _ hi
    · have hb : g.1 b ≠ 0 := by
        intro hb
        exact hi (mem_filter.mpr ⟨mem_univ _,by simp [latinMove,hb]⟩)
      exact latinShort_col h hr hm (mem_filter.mp hj).2 hb y
    · exact (hi (mem_filter.mpr ⟨mem_univ _,rfl⟩)).elim
  have h₁ := sum_congr rfl hrow
  have h₂ := sum_congr rfl hcol
  rw [sum_comm] at h₁
  simpa only [sum_const,smul_eq_mul] using h₁.symm.trans h₂

end
end GraphMatroidZenith
