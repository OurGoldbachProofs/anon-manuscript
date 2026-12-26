import GraphMatroidZenithCore.LatinExpansion

/-! Unpaired colors. A fixed row meeting a moving column block spends its
whole degree there. Two such rows force a zero determinant or coefficient. -/

noncomputable section
namespace GraphMatroidZenith
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem latinRename_le_iff (r c : Equiv.Perm ι) (D : LatinBoard ι) :
    latinRename r c D ≤ latinJ ι ↔ D ≤ latinJ ι := by
  rw [latinJ_le,latinJ_le]
  constructor
  · rintro h ⟨i,j⟩
    simpa only [latinRename_apply,Equiv.symm_apply_apply] using h (r i,c j)
  · rintro h ⟨i,j⟩
    rw [latinRename_apply]
    apply h

omit [DecidableEq ι] in
theorem latinRename_rest (r c : Equiv.Perm ι) (D : LatinBoard ι) :
    latinJ ι - latinRename r c D = latinRename r c (latinJ ι - D) := by
  ext ⟨i,j⟩
  simp [Finsupp.tsub_apply,latinRename_apply,latinJ_apply]

variable {p k m : ℕ} [Fact p.Prime]
local notation "I" => LatinIndex p k m

def latinBoxMove (g : LongRot p k) (x : ↥(latinBox I)) : ↥(latinBox I) :=
  ⟨latinRename (latinMove m g.1) (latinMove m g.2) x.val,
    latinBox_mem.mpr ((latinRename_le_iff _ _ _).mpr (latinBox_mem.mp x.property))⟩

theorem latinBox_zero (x : ↥(latinBox I)) : latinBoxMove 0 x = x := by
  apply Subtype.ext
  simp only [latinBoxMove,Prod.fst_zero,Prod.snd_zero,latinMove_zero]
  ext ⟨i,j⟩
  rfl

theorem latinBox_add (g h : LongRot p k) (x : ↥(latinBox I)) :
    latinBoxMove (g+h) x = latinBoxMove g (latinBoxMove h x) := by
  apply Subtype.ext
  simp only [latinBoxMove,Prod.fst_add,Prod.snd_add,latinMove_add]
  ext ⟨i,j⟩
  rfl

theorem latinBox_fixed {g : LongRot p k} {x : ↥(latinBox I)} (hx : latinBoxMove g x = x) :
    LatinFixed g x.val :=
  latinFixed_of_rename (congrArg Subtype.val hx)

theorem latinLive_charge (hp : 5 ≤ p) (a : I) {D : LatinBoard I} {g : LongRot p k}
    (h : LatinFixed g D) (hl : LatinLively p D) {b : Fin k} (hb : g.2 b ≠ 0) :
    latinCharge a g b D ≤ 1 :=
  latinBlock_budget hb (fun _ hi => (mem_filter.mp (mem_erase.mp hi).2).2)
    h (fun i _ => hl.1.row i)
    (hl.distinct ((Fact.out : p.Prime).odd_of_ne_two (by omega))) hl.1.simple

omit [Fact p.Prime] in
theorem latinDet_live {D : LatinBoard ι} (h : latinDetWeight p D ≠ 0) :
    LatinLively p D := by
  by_cases hr : LatinRegular p D
  · simp only [latinDetWeight,hr,↓reduceIte] at h
    exact ⟨hr,Or.inr h⟩
  · simp [latinDetWeight,hr] at h

omit [Fact p.Prime] in
theorem latinDetWeight_first [Nonempty ι] (p : ℕ) (D : LatinBoard ι) :
    (p : ℤ) ∣ latinDetWeight p D := by
  by_cases h : latinDetWeight p D = 0
  · simp [h]
  have hr := (latinDet_live h).1
  simp only [latinDetWeight,hr,↓reduceIte]
  exact latinDet_first hr

def latinDetExpansion (a : I) (hp : 5 ≤ p) (hm : m < p) (hm' : 0 < m) :
    LatinExpansion a 0 1 0 (latinDPoly p I) := by
  have : Nonempty I := ⟨a⟩
  refine {
    X := ↥(latinBox I)
    board := Subtype.val
    weight := fun x => latinDetWeight p x.val
    act := latinBoxMove
    zero := latinBox_zero
    add := latinBox_add
    renamed := fun _ _ => rfl
    invariant := ?_
    agrees := fun _ _ => rfl
    ordinary := fun x => by simpa using latinDetWeight_first p x.val
    moving := ?_
    charged := ?_ }
  · intro g x
    simp only [latinBoxMove,latinDetWeight_rename,latinMove_sign hp,Units.val_one,one_mul]
  · intro x g hx hg C hc hf hd
    by_cases he : m = 1
    · simpa [latinFullCost,he] using latinDetWeight_first p x.val
    by_cases h : latinDetWeight p x.val = 0
    · simp [h]
    have hr := (latinDet_live h).1
    simp only [latinFullCost,he,↓reduceIte,latinDetWeight,hr]
    exact (latinCorner_two hp hm (by omega) (latinBox_fixed hx) hf hr hc hd hg).1
  · intro x g hx b hb
    by_cases h : latinDetWeight p x.val = 0
    · simp [h]
    have hh := latinLive_charge hp a (latinBox_fixed hx) (latinDet_live h) hb
    apply dvd_trans (pow_dvd_pow (p : ℤ) (show 2*0+1+0+latinCharge a g b x.val ≤ 1+1 by omega))
    rw [pow_add]
    exact mul_dvd_mul_left _ (by simpa using latinDetWeight_first p x.val)

def latinErrorExpansion (a : I) (hp : 5 ≤ p) :
    LatinExpansion a 0 0 1 (latinEPoly p I) := by
  have : Nonempty I := ⟨a⟩
  have hs (x : ↥(latinBox I)) := latinJ_le.mp (latinBox_mem.mp x.property)
  have he (x : ↥(latinBox I)) := latinDelta_two (p := p) (hs x)
  refine {
    X := ↥(latinBox I)
    board := Subtype.val
    weight := fun x => latinDelta p x.val
    act := latinBoxMove
    zero := latinBox_zero
    add := latinBox_add
    renamed := fun _ _ => rfl
    invariant := ?_
    agrees := ?_
    ordinary := he
    moving := ?_
    charged := ?_ }
  · intro g x
    simp only [latinBoxMove,latinDelta,latinPower_rename,latinDetWeight_rename,
      latinMove_sign hp,Units.val_one,one_mul,one_pow]
  · intro D h
    exact (latinEPoly_coeff p h).trans (latinSeries_box (latinDelta p) h).symm
  · intro x _ _ _ _ _ _ _
    simpa [latinFullCost] using he x
  · intro x g hx b hb
    by_cases h : latinDelta p x.val = 0
    · simp [h]
    have hh := latinLive_charge hp a (latinBox_fixed hx) (latinDelta_live (hs _) h) hb
    rw [pow_zero,one_mul]
    exact dvd_trans (pow_dvd_pow _ (by omega)) (he x)

end GraphMatroidZenith
