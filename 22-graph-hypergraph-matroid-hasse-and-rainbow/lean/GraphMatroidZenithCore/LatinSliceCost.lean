import GraphMatroidZenithCore.LatinSlice
import GraphMatroidZenithCore.LatinSwitched

/-! Divisibility for arbitrary exceptional exponents, including the two extremes. -/

namespace GraphMatroidZenith
open Finset Matrix GraphMatroidUltimate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {p m h t : ℕ} {x : LatinTriple ι} {a b d : ι}

theorem sliceEmpty (hn : sliceWeight p h t a b d x ≠ 0) :
    ∀ i, x.2.1 (i,b) = 0 := by
  have he := prod_ne_zero_iff.mp (right_ne_zero_of_mul (right_ne_zero_of_mul hn)) b (mem_univ _)
  have hh : latinCol x.2.1 b = 0 := by
    by_contra hh
    simp [latinHere,latinBin,zero_pow hh] at he
  exact fun i => (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hh i (mem_univ i)

variable [Fact p.Prime]

theorem sliceCost_row (hp : 5 ≤ p) (hc : Fintype.card ι = 2*p+m)
    (hx : x ∈ latinAll ι) (hr : LatinRegular m x.2.2) (hn : sliceWeight p h t a b d x ≠ 0)
    {i : ι} (hi : i ≠ a) (hh : latinDeg x.1 i ≠ p) :
    (p : ℤ) ∣ latinBin (latinHere (latinDeg x.1 i) i a) (sliceDegree p h a i) 1 1 := by
  have he : latinDeg x.1 i ≤ 2*p-1 := by
    have ht := (latinDegrees_pair hc hx hr i).1
    by_contra h
    have hz : latinDeg x.2.1 i = 0 := by omega
    have hd : (latinMatrix ℤ x.2.1).adjugate b a = 0 := by
      rw [Matrix.adjugate_apply]
      apply Matrix.det_eq_zero_of_row_eq_zero i
      intro j
      have hu : x.2.1 (i,j) = 0 :=
        (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz j (mem_univ j)
      simp [Matrix.updateRow_apply,hi,latinMatrix,hu]
    simp [sliceWeight,hd] at hn
  simp only [sliceDegree,latinBin,latinHere,hi,↓reduceIte,one_pow,one_mul,Int.natCast_dvd_natCast]
  by_cases h : latinDeg x.1 i < p
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact dvd_zero _
  · exact latinShear (Fact.out : p.Prime) (by omega) (by omega)

theorem sliceCost_one (hp : 5 ≤ p) (hc : Fintype.card ι = 2*p+m)
    (hx : x ∈ latinAll ι) (hr : LatinRegular m x.2.2) (a b d : ι) :
    (p : ℤ) ∣ sliceWeight p h t a b d x := by
  by_cases hn : sliceWeight p h t a b d x = 0
  · simp [hn]
  by_cases hh : ∀ i, i ≠ a → latinDeg x.1 i = p
  · have he (i : ι) (hi : i ≠ a) : latinDeg x.2.1 i = p := by
      have ht := (latinDegrees_pair hc hx hr i).1
      rw [hh i hi] at ht
      omega
    have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u,hu⟩ := exists_ne b
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (latinEmpty_minor _ hu (sliceEmpty hn) he) _) _
  · push Not at hh
    obtain ⟨i,hi,he⟩ := hh
    apply dvd_mul_of_dvd_right
    apply dvd_mul_of_dvd_left
    exact dvd_trans (sliceCost_row hp hc hx hr hn hi he)
      (dvd_prod_of_mem (fun j => latinBin (latinHere (latinDeg x.1 j) j a)
        (sliceDegree p h a j) 1 1) (mem_univ i))

local notation "I" => LatinIndex p 2 m

theorem sliceCost_fixed (hp : 5 ≤ p) (hm : m < p) (hm' : 2 ≤ m)
    {g : LongRot p 2} (hg : g ≠ 0) {x : ↥(latinAll I)} (hx : latinAct g x = x)
    (hr : LatinRegular m x.val.2.2) {a b d : I} (ha : latinMove m g.1 a = a)
    (hb : latinMove m g.2 b = b) (hd : latinMove m g.2 d = d) :
    (p : ℤ)^(1 + #(latinStill g.1) + 1) ∣ sliceWeight p h t a b d x.val := by
  by_cases hn : sliceWeight p h t a b d x.val = 0
  · simp [hn]
  obtain ⟨hA,hB,hC⟩ := latinFixed_act hx
  have hs := latinTriple_small ((latinAll_mem _).mp x.property)
  by_cases hu : ∀ j, g.1 j ≠ 0
  · have hz : latinStill g.1 = ∅ := by simp [latinStill,hu]
    rw [hz,card_empty,show 1+0+1=2 by rfl,sq]
    have h₁ := latinCorner_minor hp hm hm' hA hC hr
      (fun e => by specialize hs e; omega) hu ha hd
    have h₂ := latinCorner_minor hp hm hm' hB hC hr
      (fun e => by specialize hs e; omega) hu ha hb
    exact dvd_mul_of_dvd_left (mul_dvd_mul h₁ h₂) _
  push Not at hu
  obtain ⟨j,hj⟩ := hu
  have hv : 1 ≤ #(latinStill g.1) := card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  let s := (latinRowsStill m g.1).erase a
  let L := s.filter fun i => latinDeg x.val.1 i = p
  let H := s.filter fun i => ¬latinDeg x.val.1 i = p
  have hrA (i : I) (hi : i ∈ L) : latinDeg x.val.1 i = p := (mem_filter.mp hi).2
  have hrB (i : I) (hi : i ∈ L) : latinDeg x.val.2.1 i = p := by
    have ht := (latinDegrees_pair latinIndex_card x.property hr i).1
    rw [hrA i hi] at ht
    omega
  have hu : a ∉ L := fun hl => (mem_erase.mp (mem_filter.mp hl).1).1 rfl
  have hw : (latinMatrix ℤ x.val.1).adjugate d a *
      (latinMatrix ℤ x.val.2.1).adjugate b a ≠ 0 := left_ne_zero_of_mul hn
  have hsize : #L ≤ 2 :=
    latinCollision (D := fun _ : Fin 0 => 0) hp hm (by omega)
      (fun e => by simpa [add_assoc] using hs e) hA hB hC
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) hr hg
      (fun _ hi => (mem_filter.mp (mem_erase.mp (mem_filter.mp hi).1).2).2) hrA hrB
      (latinMinor_distinct (left_ne_zero_of_mul hw) hu)
      (latinMinor_distinct (right_ne_zero_of_mul hw) hu)
  have hlarge : 1 + #(latinStill g.1) + 1 ≤ #H := by
    have he : #L + #H = #s :=
      card_filter_add_card_filter_not (fun i => latinDeg x.val.1 i = p)
    have hm₁ : a ∈ latinRowsStill m g.1 := mem_filter.mpr ⟨mem_univ _,ha⟩
    unfold s at he
    rw [card_erase_of_mem hm₁,latinStill_size] at he
    have hmul := Nat.mul_le_mul_left (#(latinStill g.1)) hp
    omega
  apply dvd_mul_of_dvd_right
  apply dvd_mul_of_dvd_left
  apply dvd_trans (pow_dvd_pow (p : ℤ) hlarge)
  rw [← prod_const]
  apply dvd_trans _ (prod_dvd_prod_of_subset H univ _ (subset_univ H))
  apply prod_dvd_prod_of_dvd
  intro i hi
  exact sliceCost_row hp latinIndex_card x.property hr hn (mem_erase.mp (mem_filter.mp hi).1).1
    (mem_filter.mp hi).2

end GraphMatroidZenith
