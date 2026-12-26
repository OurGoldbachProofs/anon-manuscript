import GraphMatroidZenithCore.LatinTransfer

/-! The untranslated coefficient selects regular boards. -/

noncomputable section
namespace GraphMatroidZenith

open Finset Matrix GraphMatroidUltimate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {p m : ℕ} {x : LatinTriple ι}

theorem latinDegrees_pair (hn : Fintype.card ι = 2*p+m) (hx : x ∈ latinAll ι)
    (hc : LatinRegular m x.2.2) (i : ι) :
    latinDeg x.1 i + latinDeg x.2.1 i = 2*p ∧ latinCol x.1 i + latinCol x.2.1 i = 2*p := by
  have hs := latinTriple_small ((latinAll_mem x).mp hx)
  constructor
  · apply Nat.add_right_cancel (m := m)
    unfold latinDeg
    rw [← hn]
    conv_lhs => rw [← hc.row i,← sum_add_distrib, ← sum_add_distrib]
    simp [hs]
  · apply Nat.add_right_cancel (m := m)
    unfold latinCol
    rw [← hn]
    conv_lhs => rw [← hc.col i,← sum_add_distrib, ← sum_add_distrib]
    simp [hs]

omit [Fintype ι] in
theorem latinHere_eq {n : ℕ} (hp : 2 ≤ p) {i a : ι} (h : latinHere n i a = latinHere p i a) :
    n = p := by
  unfold latinHere at h
  split at h <;> omega

theorem latinSelected (hp : 2 ≤ p) (hn : Fintype.card ι = 2*p+m)
    (hx : x ∈ latinAll ι) (hc : LatinRegular m x.2.2) {a b d : ι}
    (h : latinPack 0 p a b d b d x ≠ 0) : LatinRegular p x.1 ∧ LatinRegular p x.2.1 := by
  have hs := latinTriple_small ((latinAll_mem _).mp hx)
  have hr := prod_ne_zero_iff.mp (left_ne_zero_of_mul (right_ne_zero_of_mul h))
  have ht := prod_ne_zero_iff.mp (right_ne_zero_of_mul (right_ne_zero_of_mul h))
  have hA (i : ι) : latinDeg x.1 i = p := by
    specialize hr i (mem_univ _)
    simp only [latinRowBin,latinBin_identity] at hr
    apply latinHere_eq (i := i) (a := a) hp
    exact of_not_not (fun he => hr (ite_eq_right he))
  have hB (i : ι) : latinDeg x.2.1 i = p := by
    have hu := (latinDegrees_pair hn hx hc i).1
    rw [hA] at hu
    omega
  have hD (j : ι) (hj : j ≠ b) : latinCol x.2.1 j = p := by
    specialize ht j (mem_univ _)
    simp only [latinColBin,hj,↓reduceIte,neg_zero,latinBin_identity] at ht
    apply latinHere_eq (i := j) (a := d) hp
    exact of_not_not (fun he => ht (ite_eq_right he))
  have hD' (j : ι) : latinCol x.2.1 j = p := by
    by_cases hj : j = b
    · subst j
      have eq : ∑ j, latinCol x.2.1 j = ∑ _j : ι, p := by
        unfold latinCol
        rw [sum_comm]
        exact sum_congr rfl (fun i _ => hB i)
      rw [← add_sum_erase _ _ (mem_univ b), ← add_sum_erase _ (fun _ => p) (mem_univ b)] at eq
      have he : ∑ j ∈ univ.erase b, latinCol x.2.1 j = ∑ _j ∈ univ.erase b, p :=
        sum_congr rfl (fun j hu => hD j (mem_erase.mp hu).1)
      rw [he] at eq
      exact Nat.add_right_cancel eq
    · exact hD j hj
  refine ⟨⟨fun e => by specialize hs e; omega,hA,?_⟩,
    ⟨fun e => by specialize hs e; omega,hB,hD'⟩⟩
  intro j
  have hu := (latinDegrees_pair hn hx hc j).2
  rw [hD'] at hu
  change latinCol x.1 j = p
  omega

theorem latinPacked_det (hp : 2 ≤ p) (hn : Fintype.card ι = 2*p+m)
    (a : ι) (hx : x ∈ latinAll ι) (hc : LatinRegular m x.2.2) :
    latinDetWeight p x.1 * latinDetWeight p x.2.1 =
      (p : ℤ)^2 * ∑ b, ∑ d, latinPack 0 p a b d b d x := by
  classical
  by_cases hh : LatinRegular p x.1 ∧ LatinRegular p x.2.1
  · obtain ⟨hA,hB⟩ := hh
    have hr : latinRowsWeight 0 p a x.1 = 1 := by
      simp [latinRowsWeight, latinRowBin, latinBin_identity, latinDeg,hA.row]
    have ht (b d : ι) : latinColsWeight 0 p b d d x.2.1 = 1 := by
      simp [latinColsWeight, latinColBin, latinBin_identity, latinCol,hB.col]
    have hAc (j : ι) : ∑ i, latinMatrix ℤ x.1 i j = (p : ℤ) := by
      simp only [latinMatrix,of_apply,← Nat.cast_sum,hA.col]
    have hBc (j : ι) : ∑ i, latinMatrix ℤ x.2.1 i j = (p : ℤ) := by
      simp only [latinMatrix,of_apply,← Nat.cast_sum,hB.col]
    simp only [latinDetWeight,hA,hB,↓reduceIte,latinPack,hr,ht,mul_one]
    rw [latinCofactor_cols _ a _ hAc,latinCofactor_cols _ a _ hBc]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  · have he (b d : ι) : latinPack 0 p a b d b d x = 0 :=
      of_not_not fun hu => hh (latinSelected hp hn hx hc hu)
    simp only [he,sum_const_zero,mul_zero,latinDetWeight]
    split_ifs <;> first | exact (hh ⟨by assumption, by assumption⟩).elim | simp

def latinSwitched (p : ℕ) (a b d : ι) (x : LatinTriple ι) := latinPack 1 p a b d d b x

/-- The original global sum as a sum of weights with only one color at column b.
The row a can be any prescribed row. -/
theorem latinSwitch (hp : 2 ≤ p) (hn : Fintype.card ι = 2*p+m) (a : ι)
    (W : LatinBoard ι → ℤ)
    (hreg : ∀ y ∈ latinAll ι, W y.2.2 ≠ 0 → LatinRegular m y.2.2) :
    (∑ x ∈ latinAll ι, latinDetWeight p x.1 * latinDetWeight p x.2.1 * W x.2.2) =
       (p : ℤ)^2 * ∑ b, ∑ d, ∑ x ∈ latinAll ι, W x.2.2 * latinSwitched p a b d x := by
  have ht (y : LatinTriple ι) (hy : y ∈ latinAll ι) :
      latinDetWeight p y.1 * latinDetWeight p y.2.1 * W y.2.2 =
        (p : ℤ)^2 * ∑ b, ∑ d, W y.2.2 * latinPack 0 p a b d b d y := by
    by_cases h : W y.2.2 = 0
    · simp [h]
    have hC := hreg _ hy h
    rw [latinPacked_det hp hn a hy hC]
    simp_rw [← Finset.mul_sum]
    ring
  unfold latinSwitched
  simp_rw [← latinTransfer]
  calc
    _ = ∑ y ∈ latinAll ι, (p : ℤ)^2 * ∑ b, ∑ d,
        W y.2.2 * latinPack 0 p a b d b d y := sum_congr rfl ht
    _ = _ := by
      rw [← Finset.mul_sum,sum_comm]
      exact congrArg ((p : ℤ)^2 * ·) (sum_congr rfl fun _ _ => sum_comm)

end GraphMatroidZenith
