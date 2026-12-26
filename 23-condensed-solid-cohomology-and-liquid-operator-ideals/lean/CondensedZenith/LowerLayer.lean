import CondensedZenith.LowerCompression

/-! A superlevel argument for testing linear inequalities on signed rectangles. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedZenith.Anisotropic
open CondensedFrontier.Lower
open Finset

lemma levels (s : Finset I) (d : Vec) :
    ∀ w : Vec, (∀ i ∈ s, 0 ≤ w i) →
      (∀ t : ℝ, 0 < t → 0 ≤ ∑ i ∈ s, if t ≤ w i then d i else 0) →
      0 ≤ ∑ i ∈ s, d i * w i := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro w hw h
    rcases s.eq_empty_or_nonempty with h₀|h₀
    · simp [h₀]
    obtain ⟨j,hj,hm⟩ := exists_min_image s w h₀
    have hb : 0 ≤ w j := hw _ hj
    have small := ih (s.erase j) (erase_ssubset hj) (fun i => w i-w j)
      (fun i hi => sub_nonneg.mpr (hm i (mem_of_mem_erase hi)))
    have he : 0 ≤ ∑ i ∈ s.erase j, d i * (w i-w j) := by
      apply small
      intro t ht
      have hh := h (t+w j) (add_pos_of_pos_of_nonneg ht hb)
      rw [← sum_erase_add _ _ hj] at hh
      simp only [show ¬t+w j ≤ w j by linarith only [ht],ite_false,add_zero] at hh
      simpa only [le_sub_iff_add_le] using hh
    have he' : 0 ≤ ∑ i ∈ s, d i * (w i-w j) := by
      rw [← sum_erase_add _ _ hj]
      simpa only [sub_self,mul_zero,add_zero] using he
    clear he
    have he := he'
    simp only [mul_sub,sum_sub_distrib,← Finset.sum_mul] at he
    rcases eq_or_lt_of_le hb with h₁|h₁
    · simpa only [← h₁,mul_zero,sub_zero] using he
    have hsum : 0 ≤ ∑ i ∈ s, d i := by
      refine (h (w j) h₁).trans_eq (sum_congr rfl fun i hi => ?_)
      exact ite_eq_left (hm i hi)
    linarith only [he,mul_nonneg hsum hb]

def polarity (x : ℝ) : ℝ := if x < 0 then -1 else 1
def layer (x : Vec) (t : ℝ) : Vec := fun i =>
  if t ≤ |x i| then polarity (x i) else 0

lemma polarityAbs (x : ℝ) : |polarity x| = 1 := by
  unfold polarity
  split <;> norm_num

lemma polarityMul (x : ℝ) : polarity x * |x| = x := by
  unfold polarity
  split
  · rename_i h
    rw [abs_of_neg h]
    ring
  · rename_i h
    rw [abs_of_nonneg (not_lt.mp h),one_mul]

/-- An inequality homogeneous on each orthant follows from its signed layers. -/
lemma liftLayer (x a b : Vec)
    (h : ∀ t : ℝ, 0 < t → ∑ i, a i * layer x t i ≤ ∑ i, b i * |layer x t i|) :
    ∑ i, a i * x i ≤ ∑ i, b i * |x i| := by
  let d (i : I) := b i-a i*polarity (x i)
  have aux (t : ℝ) (ht : 0 < t) :
      0 ≤ ∑ i, if t ≤ |x i| then d i else 0 := by
    have hp := sub_nonneg.mpr (h t ht)
    rw [← sum_sub_distrib] at hp
    refine hp.trans_eq (sum_congr rfl fun i _ => ?_)
    unfold layer d
    split <;> simp [polarityAbs]
  refine sub_nonneg.mp ?_
  rw [← sum_sub_distrib]
  refine (levels univ d (fun i => |x i|) (fun _ _ => abs_nonneg _) aux).trans_eq
    (sum_congr rfl fun i _ => ?_)
  rw [show d i = _ from rfl,sub_mul,mul_assoc (a i),polarityMul]

def probe (P : Mat) (x y : Vec) := ∑ i, ∑ j, P i j * (x i * y j)

lemma priceExpansion (x y : Vec) :
    bill x y = ∑ i, ∑ j, wt i * wt j * (|x i| * |y j|) := by
  unfold bill mass
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Matrix.vecMulVec_apply,lift,abs_mul,abs_of_pos (wtPos _)]
  ring

lemma liftRow (x y : Vec) (P : Mat) (q : ℝ)
    (h : ∀ t : ℝ, 0 < t → probe P (layer x t) y ≤ q * bill (layer x t) y) :
    probe P x y ≤ q * bill x y := by
  let a (i : I) := ∑ j, P i j * y j
  let b (i : I) := ∑ j, q * (wt i * wt j) * |y j|
  have hA (u : Vec) : probe P u y = ∑ i, a i * u i := by
    refine sum_congr rfl fun i _ => ?_
    rw [show a i = ∑ j, P i j * y j from rfl,Finset.sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  have hB (u : Vec) : q * bill u y = ∑ i, b i * |u i| := by
    rw [priceExpansion,Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold b
    rw [Finset.sum_mul,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [hA,hB] at h ⊢
  exact liftLayer x a b h

lemma billSwap (x y : Vec) : bill x y = bill y x := by
  simp only [bill,mass_rank]
  exact mul_comm _ _

lemma probeSwap (P : Mat) (x y : Vec) : probe P x y = probe P.transpose y x := by
  unfold probe
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Matrix.transpose_apply,mul_comm (x j)]

theorem signedRectangles (x y : Vec) (P : Mat) (q : ℝ)
    (h : ∀ s : ℝ, 0 < s → ∀ t : ℝ, 0 < t →
      probe P (layer x s) (layer y t) ≤ q * bill (layer x s) (layer y t)) :
    probe P x y ≤ q * bill x y := by
  apply liftRow
  intro s hs
  rw [probeSwap,billSwap]
  apply liftRow
  intro t ht
  rw [← probeSwap,← billSwap]
  exact h s hs t ht

end CondensedZenith.Anisotropic
