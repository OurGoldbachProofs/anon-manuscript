import GraphMatroidZenithCore.LatinSelect
import GraphMatroidUltimateCore.LatinInvariant

/-! The entire shifted slice vanishes to first order before counting rotations. -/

namespace GraphMatroidZenith
open Finset Matrix GraphMatroidUltimate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {p m : ℕ} {x : LatinTriple ι} {a b d : ι}

theorem latinEmpty_minor (D : LatinBoard ι) {u : ι} (hu : u ≠ b)
    (h : ∀ i, D (i,b) = 0) (hr : ∀ i, i ≠ a → latinDeg D i = p) :
    (p : ℤ) ∣ (latinMatrix ℤ D).adjugate b a := by
  let M := (latinMatrix ℤ D).updateRow a (Pi.single b 1)
  have hz : M.adjugate u a = 0 := by
    rw [Matrix.adjugate_apply,← Matrix.det_transpose]
    apply Matrix.det_eq_zero_of_row_eq_zero b
    intro j
    simp [M, Matrix.transpose_apply, Matrix.updateRow_apply, latinMatrix, hu.symm, h]
  rw [Matrix.adjugate_apply,latinCofactor_rows M u]
  apply dvd_sum
  intro i _
  by_cases hi : i = a
  · simp [hi,hz]
  · have he : ∑ j, M i j = (p : ℤ) := by
      simp only [M,updateRow_apply,hi,↓reduceIte,latinMatrix,of_apply,← Nat.cast_sum]
      exact congrArg Nat.cast (hr i hi)
    rw [he]
    exact dvd_mul_left _ _

theorem latinEmpty (hn : latinSwitched p a b d x ≠ 0) :
    ∀ i, x.2.1 (i,b) = 0 := by
  have he := prod_ne_zero_iff.mp
    (right_ne_zero_of_mul (right_ne_zero_of_mul hn)) b (mem_univ _)
  have hh : latinCol x.2.1 b = 0 := by
    by_contra hh
    simp [latinColBin,latinHere,zero_pow hh] at he
  exact fun i => (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hh i (mem_univ i)

theorem latinOrdinary_high (hc : Fintype.card ι = 2*p+m)
    (hx : x ∈ latinAll ι) (hr : LatinRegular m x.2.2) (hn : latinSwitched p a b d x ≠ 0) {i : ι} (hi : i ≠ a) :
    latinDeg x.1 i ≤ 2*p-1 := by
  have he := (latinDegrees_pair hc hx hr i).1
  by_contra h
  have hz : latinDeg x.2.1 i = 0 := by omega
  have hh : (latinMatrix ℤ x.2.1).adjugate b a = 0 := by
    rw [Matrix.adjugate_apply]
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    have ht : x.2.1 (i,j) = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz j (mem_univ _)
    simp [updateRow_apply, hi, latinMatrix,ht]
  simp [latinSwitched,latinPack,hh] at hn

theorem latinOrdinary_cost [Fact p.Prime] (hp : 5 ≤ p)
    (hc : Fintype.card ι = 2*p+m) (hx : x ∈ latinAll ι) (hr : LatinRegular m x.2.2)
    (hn : latinSwitched p a b d x ≠ 0) {i : ι} (hi : i ≠ a)
    (hh : latinDeg x.1 i ≠ p) :
    (p : ℤ) ∣ latinRowBin 1 p a i (latinHere (latinDeg x.1 i) i a) := by
  have he := latinOrdinary_high hc hx hr hn hi
  simp only [latinRowBin,latinBin,latinHere,hi,↓reduceIte,one_pow,one_mul,
    Int.natCast_dvd_natCast]
  by_cases h : latinDeg x.1 i < p
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact dvd_zero _
  · exact latinShear (Fact.out : p.Prime) (by omega) (by omega)

theorem latinExtremeCost [Fact p.Prime] (hp : 5 ≤ p) (hc : Fintype.card ι = 2*p+m)
    (hx : x ∈ latinAll ι) (hr : LatinRegular m x.2.2) (a b d : ι) : (p : ℤ) ∣ latinSwitched p a b d x := by
  by_cases hn : latinSwitched p a b d x = 0
  · simp [hn]
  by_cases hh : ∀ i, i ≠ a → latinDeg x.1 i = p
  · have he (i : ι) (hi : i ≠ a) : latinDeg x.2.1 i = p := by
      have ht := (latinDegrees_pair hc hx hr i).1
      rw [hh i hi] at ht
      omega
    have hne : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u,hu⟩ := exists_ne b
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (latinEmpty_minor _ hu (latinEmpty hn) he) _) _
  · push Not at hh
    obtain ⟨i,hi,he⟩ := hh
    apply dvd_mul_of_dvd_right
    apply dvd_mul_of_dvd_left
    exact dvd_trans (latinOrdinary_cost hp hc hx hr hn hi he) (dvd_prod_of_mem _ (mem_univ i))

theorem latinColumn_cost [Fact p.Prime] (hp : 5 ≤ p)
    (hc : Fintype.card ι = 2*p+m) (hx : x ∈ latinAll ι) (hr : LatinRegular m x.2.2)
    (hn : latinSwitched p a b d x ≠ 0) {j : ι} (hj : j ≠ b) (hj' : j ≠ d)
    (hh : latinCol x.2.1 j ≠ p) :
    (p : ℤ) ∣ latinColBin 1 p b d j (latinHere (latinCol x.2.1 j) j b) := by
  have he := (latinDegrees_pair hc hx hr j).2
  have hu : latinCol x.2.1 j ≤ 2*p-1 := by
    by_contra h
    have hz : latinCol x.1 j = 0 := by omega
    have ha : (latinMatrix ℤ x.1).adjugate d a = 0 := by
      rw [← latinFlip_minor,Matrix.adjugate_apply]
      apply Matrix.det_eq_zero_of_row_eq_zero j
      intro i
      have ht : x.1 (i,j) = 0 :=
        (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz i (mem_univ _)
      simp [updateRow_apply,hj',latinMatrix,latinFlip_apply,ht]
    simp [latinSwitched,latinPack,ha] at hn
  simp only [latinColBin,latinBin,latinHere,hj,hj',↓reduceIte]
  apply dvd_mul_of_dvd_right
  rw [Int.natCast_dvd_natCast]
  by_cases h : latinCol x.2.1 j < p
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact dvd_zero _
  · exact latinShear (Fact.out : p.Prime) (by omega) (by omega)

end GraphMatroidZenith
