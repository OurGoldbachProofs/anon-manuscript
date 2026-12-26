import GraphMatroidZenithCore.LatinCollision

/-! Rotation-summed error of the two determinant substitutions. -/

noncomputable section
namespace GraphMatroidZenith
open Finset Matrix GraphMatroidUltimate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {p m : ℕ} [Fact p.Prime]

open scoped Classical in
def latinDetWeight (p : ℕ) (A : LatinBoard ι) : ℤ :=
  if LatinRegular p A then (latinMatrix ℤ A).det else 0

def latinT (p m : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] : ℤ :=
  ∑ x ∈ latinAll ι, latinDetWeight p x.1 * latinDetWeight p x.2.1 * latinPower ℤ m x.2.2

def latinErr (p : ℕ) (x : LatinTriple ι) : ℤ :=
  (Fintype.card ι : ℤ)^2 * (latinPower ℤ p x.1 * latinPower ℤ p x.2.1 ) -
    (((p-1).factorial : ℤ)^Fintype.card ι)^2 *
      (latinDetWeight p x.1 * latinDetWeight p x.2.1 )

theorem latinDetWeight_rename (p : ℕ) (r c : Equiv.Perm ι) (D : LatinBoard ι) :
    latinDetWeight p (latinRename r c D) = ((r.sign : ℤ) * (c.sign : ℤ)) * latinDetWeight p D := by
  classical
  simp [latinDetWeight,latinRegular_rename_iff,latinMatrix_det_rename,mul_ite]

omit [Fact p.Prime] in
theorem latinErr_regular {x : LatinTriple ι} (hx : x ∈ latinAll ι)
    (hn : latinErr p x ≠ 0) :
    LatinRegular p x.1 ∧ LatinRegular p x.2.1 := by
  have hs := latinTriple_small ((latinAll_mem x).mp hx)
  have huv {k : ℕ} {D : LatinBoard ι} (hd : ∀ e, D e ≤ 1) (h : ¬ LatinRegular k D) :
      latinPower ℤ k D = 0 ∧ latinDetWeight k D = 0 := by
    exact ⟨by_contra fun hu => h (latinPower_regular hd hu),by simp [latinDetWeight,h]⟩
  refine ⟨?_,?_⟩
  · by_contra h
    obtain ⟨h₁,h₂⟩ := huv (fun e => by specialize hs e; omega) h
    simp [latinErr,h₁,h₂] at hn
  · by_contra h
    obtain ⟨h₁,h₂⟩ := huv (fun e => by specialize hs e; omega) h
    simp [latinErr,h₁,h₂] at hn

omit [Fact p.Prime] in
theorem latinDet_first [Nonempty ι] {A : LatinBoard ι} (hr : LatinRegular p A) :
    (p : ℤ) ∣ (latinMatrix ℤ A).det := by
  obtain ⟨a⟩ := ‹Nonempty ι›
  have hc (j : ι) : ∑ i, latinMatrix ℤ A i j = (p : ℤ) := by
    simp only [latinMatrix, of_apply, ← Nat.cast_sum, hr.col]
  rw [latinCofactor_cols _ a _ hc]
  exact dvd_mul_right _ _

theorem latinErr_free [Nonempty ι] {x : LatinTriple ι} (hx : x ∈ latinAll ι) :
    (p : ℤ) ^ 3 ∣ latinErr p x := by
  by_cases hn : latinErr p x = 0
  · simp [hn]
  obtain ⟨ha,hb⟩ := latinErr_regular hx hn
  let n := (Fintype.card ι : ℤ)
  let f := ((p-1).factorial : ℤ)^Fintype.card ι
  have h₁ := mul_dvd_mul (latinSingle ha) (dvd_mul_of_dvd_right (latinFirst hb) n)
  have h₂ := mul_dvd_mul (latinSingle hb) (dvd_mul_of_dvd_right (latinDet_first ha) f)
  rw [pow_succ]
  convert dvd_add h₁ h₂ using 1
  simp only [latinErr,latinDetWeight,ha,hb,↓reduceIte,n,f]
  ring

variable {k r : ℕ}
local notation "I" => LatinIndex p k m

theorem latinCorner_two {D C : LatinBoard I} {g : LongRot p k} (hp : 5 ≤ p)
    (hm : m < p) (hm' : 2 ≤ m) (hD : LatinFixed g D) (hC : LatinFixed g C)
    (hd : LatinRegular p D) (hc : LatinRegular m C) (hdis : ∀ e, D e + C e ≤ 1)
    (hg : ∀ b, g.1 b ≠ 0) :
    (p : ℤ)^2 ∣ (latinMatrix ℤ D).det ∧
    (p : ℤ)^2 ∣ (Fintype.card I : ℤ) * latinPower ℤ p D := by
  let a : I := Sum.inr ⟨0,by omega⟩
  have h := latinCorner_minor hp hm hm' hD hC hc hdis hg
    (show latinMove m g.1 a = a from rfl) (show latinMove m g.2 a = a from rfl)
  have hu : (p : ℤ)^2 ∣ (p : ℤ) * Fintype.card I * (latinMatrix ℤ D).adjugate a a := by
    rw [sq, mul_assoc]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right h _)
  have hv := (dvd_sub_left hu).mp (latinMinor_all hd a a)
  have : Nonempty I := ⟨a⟩
  exact ⟨hv,(dvd_sub_left (dvd_mul_of_dvd_right hv _)).mp (latinSingle hd)⟩

theorem latinErr_full (hp : 5 ≤ p) (hm : m < p) (hm' : 2 ≤ m) (hk : r+2 < p)
    {z : LatinPaint I r} {g : LongRot p k} (hg : g ≠ 0) (hx : latinCarry g z = z)
    (hy : latinPieces p m z.val.2 ≠ 0) (hn : latinErr p z.val.1 ≠ 0) :
    ∀ b, g.1 b ≠ 0 := by
  intro b hu
  let x := z.val.1
  obtain ⟨hA,hB⟩ := latinErr_regular z.property.1 hn
  obtain ⟨ha,hb,hc⟩ := latinFixed_paint hx
  have hC := (latinPaint_reg (z := z) hy).1
  have hu' : 1 ≤ #(latinStill g.1) := card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_univ b,hu⟩⟩
  have hs : r + 2 < #(latinRowsStill m g.1) := by
    rw [latinStill_size]
    have := Nat.mul_le_mul_right p hu'
    omega
  have hh := latinCollision hp hm (by omega) (latinPaint_small z) ha hb (hc none)
    (fun i => hc (some i))
    (fun i => ⟨(latinPaint_reg (z := z) hy).2 i,
      Or.inl (prod_ne_zero_iff.mp (right_ne_zero_of_mul hy) i (mem_univ i))⟩)
    hC hg (s := latinRowsStill m g.1) (fun _ hi => (mem_filter.mp hi).2)
    (fun i _ => hA.row i) (fun i _ => hB.row i)
  have ho := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hz : latinPower ℤ p x.1 * latinPower ℤ p x.2.1 = 0 := by
    by_contra h
    exact hs.not_ge (hh (latinPower_distinct ho (left_ne_zero_of_mul h))
      (latinPower_distinct ho (right_ne_zero_of_mul h)))
  have hz' : (latinMatrix ℤ x.1).det * (latinMatrix ℤ x.2.1).det = 0 := by
    by_contra h
    exact hs.not_ge (hh (latinDet_distinct (left_ne_zero_of_mul h))
      (latinDet_distinct (right_ne_zero_of_mul h)))
  apply hn
  simp only [latinErr,latinDetWeight,hA,hB,↓reduceIte]
  change _ * (latinPower ℤ p x.1 * latinPower ℤ p x.2.1) -
    _ * ((latinMatrix ℤ x.1).det * (latinMatrix ℤ x.2.1).det) = 0
  rw [hz,hz',mul_zero,mul_zero,sub_zero]

theorem latinErr_fixed (hp : 5 ≤ p) (hm : m < p) (hm' : 2 ≤ m)
    {z : LatinPaint I r} {g : LongRot p k} (hg : ∀ b, g.1 b ≠ 0)
    (hx : latinCarry g z = z) (hy : latinPieces p m z.val.2 ≠ 0) :
    (p : ℤ)^4 ∣ latinErr p z.val.1 := by
  by_cases hn : latinErr p z.val.1 = 0
  · simp [hn]
  obtain ⟨ha,hb,hc⟩ := latinFixed_paint hx
  obtain ⟨hA,hB⟩ := latinErr_regular z.property.1 hn
  have hC := (latinPaint_reg (z := z) hy).1
  have hs := latinPaint_small z
  obtain ⟨da,xa⟩ := latinCorner_two hp hm hm' ha (hc none) hA hC
    (fun e => by specialize hs e; omega) hg
  obtain ⟨db,xb⟩ := latinCorner_two hp hm hm' hb (hc none) hB hC
    (fun e => by specialize hs e; omega) hg
  simp only [latinErr, latinDetWeight,hA,hB,↓reduceIte]
  rw [show 4 = 2 + 2 from rfl, pow_add]
  apply dvd_sub
  · convert mul_dvd_mul xa xb using 1
    ring
  · exact dvd_mul_of_dvd_right (mul_dvd_mul da db) _

/-- All remaining long blocks are left in coefficient form. Only the first
two are replaced, and the error receives the full rotation factor. -/
theorem latinReplacement (hp : 5 ≤ p) (hm : m < p) (hm' : 2 ≤ m)
    (hk : k < p) (he : k = r+2) :
    (p : ℤ)^(3*k+1) ∣ (Fintype.card I : ℤ)^2 * latinPower ℤ (k*p+m) (latinJ I) -
      (((p-1).factorial : ℤ)^Fintype.card I)^2 * latinT p (r*p+m) I := by
  have : Nonempty I := ⟨Sum.inr ⟨0,by omega⟩⟩
  have h₀ {z : LatinPaint I r} {g : LongRot p k} (hx : latinCarry g z = z)
      (hg : g ≠ 0) (hn : latinPieces p m z.val.2 * latinErr p z.val.1 ≠ 0) :
      ∀ b, g.1 b ≠ 0 :=
    latinErr_full hp hm hm' (by omega) hg hx (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)
  have hsum : (p : ℤ)^(2*k+(r+3)) ∣ ∑ z : LatinPaint I r,
      latinPieces p m z.val.2 * latinErr p z.val.1 := by
    apply longOrbitSum latinCarry _ (r+3) latinCarry_zero latinCarry_add
    · intro g z
      rw [latinPieces_move hp]
      simp only [latinCarry, latinShift, latinErr, latinPower_rename, latinDetWeight_rename,
        latinMove_sign hp, Units.val_one, mul_one, one_pow, one_mul]
    · intro z
      rw [pow_add]
      exact mul_dvd_mul (latinPieces_dvd z) (latinErr_free z.property.1)
    · intro z g hx hg
      by_cases hn : latinPieces p m z.val.2 * latinErr p z.val.1 = 0
      · rw [hn]
        exact dvd_zero _
      have hu := h₀ hx hg hn
      have hs : (univ.filter fun j => g.1 j = 0) = ∅ := by simp [hu]
      rw [hs,card_empty,add_zero,add_assoc,pow_add]
      exact mul_dvd_mul (latinPieces_dvd z)
        (latinErr_fixed hp hm hm' hu hx (left_ne_zero_of_mul hn))
    · intro z g hx hg hz
      by_contra hn
      exact h₀ hx hg hn ⟨0,by omega⟩ (by rw [hz]; rfl)
  rw [← latinPaint_sum,show 2*k+(r+3) = 3*k+1 by omega] at hsum
  rw [show k*p+m = 2*p+(r*p+m) by rw [he]; ring,latinPower_sum,latinT,
    Finset.mul_sum,Finset.mul_sum,← sum_sub_distrib]
  convert hsum using 1
  apply sum_congr rfl
  intro x _
  unfold latinErr
  ring

end GraphMatroidZenith
