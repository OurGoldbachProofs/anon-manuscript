module

public import SymmetricTableauxAndCodingBounds.CodKrawtchouk
public import SymmetricTableauxAndCodingBounds.CodPacking

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace SymmetricTableauxAndCodingBounds.Coding

open Finset

variable {ι α : Type*} [Fintype α] [DecidableEq α]

def feature (x : ι → α) (j : ι × α) : ℤ := contrast (x j.1) j.2

def centerSum (C : Finset (ι → α)) (j : ι × α) : ℤ := ∑ x ∈ C, feature x j

lemma centerSum_eq (S : Finset (ι → α)) : centerSum S = ∑ x ∈ S, feature x := by
  funext j
  exact (Finset.sum_apply j S feature).symm

variable [Fintype ι] {C : Finset (ι → α)} {d : ℕ}

lemma feature_dot (x y : ι → α) :
    dotProduct (feature x) (feature y) = (Fintype.card α : ℤ) *
      (((Fintype.card α : ℤ) - 1) * Fintype.card ι - (Fintype.card α : ℤ) * hammingDist x y) := by
  have h (i : ι) : contrast (x i) (y i) =
      ((Fintype.card α : ℤ) - 1) - Fintype.card α * (if x i ≠ y i then 1 else 0) := by
    by_cases he : x i = y i <;> simp [contrast, he]
  unfold dotProduct feature
  rw [Fintype.sum_prod_type]
  simp_rw [contrast_gram, h]
  rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, ← mul_sum, sum_boole]
  unfold hammingDist
  ring

lemma centerSum_nonneg (S : Finset (ι → α)) :
    0 ≤ dotProduct (centerSum S) (centerSum S) :=
  sum_nonneg fun _ _ => mul_self_nonneg _

lemma centerSum_upper (sep : Separated C d) :
    dotProduct (centerSum C) (centerSum C) ≤
      (Fintype.card α : ℤ) * C.card *
        (((Fintype.card α : ℤ) - 1) * Fintype.card ι * C.card -
          (Fintype.card α : ℤ) * d * ((C.card : ℤ) - 1)) := by
  classical
  let q : ℤ := Fintype.card α
  let L : ℤ := (q - 1) * Fintype.card ι
  have h (x : ι → α) (hx : x ∈ C) :
      dotProduct (feature x) (∑ y ∈ C, feature y) ≤
        (C.card : ℤ) * (q * (L - q * d)) + q * (q * d) := by
    rw [dotProduct_sum, ← sum_ite_eq_of_mem C x (fun _ => q * (q * d)) hx,
      ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_le_sum fun y hy => ?_
    rw [feature_dot]
    change q * (L - q * hammingDist x y) ≤ q * (L - q * d) + _
    split
    next e => rw [e, hammingDist_self, Nat.cast_zero]; exact le_of_eq (by ring)
    next ne =>
      rw [add_zero]
      have hq : 0 ≤ q := Nat.cast_nonneg _
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (sep x hx y hy ne)) hq) _) hq
  rw [centerSum_eq, sum_dotProduct]
  refine (sum_le_card_nsmul _ _ _ h).trans ?_
  rw [nsmul_eq_mul]
  unfold L q
  exact le_of_eq (by ring)

theorem plotkin [Nonempty α] (sep : Separated C d) :
    C.card * (Fintype.card α * d - (Fintype.card α - 1) * Fintype.card ι) ≤
      Fintype.card α * d := by
  rcases C.eq_empty_or_nonempty with rfl | he
  · simp
  have hq := Fintype.card_pos (α := α)
  have h := nonneg_of_mul_nonneg_right ((centerSum_nonneg C).trans (centerSum_upper sep))
    (show (0 : ℤ) < (Fintype.card α : ℤ) * C.card by
      exact mul_pos (Nat.cast_pos.mpr hq) (Nat.cast_pos.mpr (card_pos.mpr he)))
  by_cases ht : (Fintype.card α - 1) * Fintype.card ι ≤ Fintype.card α * d
  · apply (Nat.cast_le (α := ℤ)).mp
    rw [Nat.cast_mul, Nat.cast_sub ht, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub hq, Nat.cast_one]
    linarith only [h]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge ht), mul_zero]
    exact Nat.zero_le _

theorem plotkin_ratio [Nonempty α] (sep : Separated C d)
    (ht : (Fintype.card α - 1) * Fintype.card ι < Fintype.card α * d) :
    C.card ≤ Fintype.card α * d /
      (Fintype.card α * d - (Fintype.card α - 1) * Fintype.card ι) :=
  (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt ht)).mpr (plotkin sep)

lemma johnson_cancel {q L M d r : ℤ} (hq : 0 < q) (hm : 0 < M)
    (h : (q * M * (L - q * r)) ^ 2 ≤ q * M * (L * M - q * d * (M - 1)) * (q * L)) :
    M * (L * d + q * r ^ 2 - 2 * L * r) ≤ L * d := by
  apply le_of_mul_le_mul_left _ (show 0 < q ^ 3 * M by positivity)
  linarith only [h]

/-- Cauchy–Schwarz applied to the code sum and a fixed center of a ball. -/
lemma center_projection {r : ℕ} (z : ι → α) (hz : ∀ x ∈ C, hammingDist x z ≤ r) :
    (Fintype.card α : ℤ) * C.card *
      (((Fintype.card α : ℤ) - 1) * Fintype.card ι - (Fintype.card α : ℤ) * r) ≤
        dotProduct (centerSum C) (feature z) := by
  rw [centerSum_eq, sum_dotProduct, mul_comm _ (C.card : ℤ), mul_assoc, ← nsmul_eq_mul,
    ← sum_const]
  refine sum_le_sum fun x hx => ?_
  rw [feature_dot]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hz x hx)) (Nat.cast_nonneg _)) _)
    (Nat.cast_nonneg _)

def johnsonGap (n q d r : ℕ) : ℕ :=
  (q - 1) * n * d + q * r ^ 2 - 2 * ((q - 1) * n) * r

/-- The Johnson inequality in a ball, with no division and no rounding. -/
theorem johnson [Nonempty α] (sep : Separated C d) {r : ℕ} (z : ι → α)
    (hz : ∀ x ∈ C, hammingDist x z ≤ r)
    (hr : Fintype.card α * r ≤ (Fintype.card α - 1) * Fintype.card ι) :
    C.card * johnsonGap (Fintype.card ι) (Fintype.card α) d r ≤
      (Fintype.card α - 1) * Fintype.card ι * d := by
  rcases C.eq_empty_or_nonempty with rfl | he
  · simp
  let q : ℤ := Fintype.card α
  let L : ℤ := (q - 1) * Fintype.card ι
  let M : ℤ := C.card
  have hq : (0 : ℤ) < q := Nat.cast_pos.mpr Fintype.card_pos
  have hm : (0 : ℤ) < M := Nat.cast_pos.mpr (card_pos.mpr he)
  have hp : 0 ≤ L - q * r := by
    have h := (Nat.cast_le (α := ℤ)).mpr hr
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one] at h
    exact sub_nonneg.mpr h
  have cs : dotProduct (centerSum C) (feature z) ^ 2 ≤
      dotProduct (centerSum C) (centerSum C) * dotProduct (feature z) (feature z) := by
    simpa only [dotProduct, sq] using
      sum_mul_sq_le_sq_mul_sq univ (centerSum C) (feature z)
  have hL : 0 ≤ L := (show 0 ≤ q * r by positivity).trans (sub_nonneg.mp hp)
  rw [feature_dot, hammingDist_self, Nat.cast_zero, mul_zero, sub_zero] at cs
  have bound : M * (L * d + q * r ^ 2 - 2 * L * r) ≤ L * d := by
    apply johnson_cancel hq hm
    exact (pow_le_pow_left₀ (mul_nonneg (mul_pos hq hm).le hp) (center_projection z hz) 2).trans
      (cs.trans (mul_le_mul_of_nonneg_right (centerSum_upper sep) (mul_nonneg hq.le hL)))
  unfold johnsonGap
  by_cases h : 2 * ((Fintype.card α - 1) * Fintype.card ι) * r ≤
      (Fintype.card α - 1) * Fintype.card ι * d + Fintype.card α * r ^ 2
  · apply (Nat.cast_le (α := ℤ)).mp
    rw [Nat.cast_mul, Nat.cast_sub h]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    exact bound
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), mul_zero]
    exact Nat.zero_le _

/-- Finite Elias–Bassalygo bound via averaging followed by the Johnson inequality. -/
theorem elias_bassalygo [DecidableEq ι] [Nonempty α] (sep : Separated C d) {r : ℕ}
    (hr : Fintype.card α * r ≤ (Fintype.card α - 1) * Fintype.card ι) :
    C.card * volume (Fintype.card ι) (Fintype.card α) r *
        johnsonGap (Fintype.card ι) (Fintype.card α) d r ≤
      Fintype.card α ^ Fintype.card ι * ((Fintype.card α - 1) * Fintype.card ι * d) := by
  obtain ⟨z,hz⟩ := sphere_average C r
  refine (Nat.mul_le_mul_right _ hz).trans ?_
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (johnson
    (sep.subset (filter_subset (fun x => hammingDist x z ≤ r) C)) z
    (fun _ h => (mem_filter.mp h).2) hr)

end SymmetricTableauxAndCodingBounds.Coding
