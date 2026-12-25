import CondensedDeep.IdentityBlocks
import CondensedDeep.IdentityEnvelope
import CondensedDeep.IdentityLimit

/-! The rounded dimension and the exact exponents for the finite block
construction. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

noncomputable section
namespace CondensedDeep.Degree
open Finset Envelope Layers Newton
open CondensedAnalytic.OperatorIdeals.C3

def cut (r l : ℕ) := min l (7*(r-l)/2)
def expon (l m t : ℕ) : ℝ :=
  -(l:ℝ)^2/2-(m:ℝ)^2/2+(m:ℝ)*t+((l:ℝ)-m)/2

variable {r l m t q : ℕ}

lemma cut_le (r l : ℕ) : cut r l ≤ l := min_le_left _ _

lemma cut_eq (hl : l ≤ r) (hr : 1 ≤ r) :
    (cut r l:ℝ)/r ≤ Envelope.threshold (7/18) ((l:ℝ)/r) ∧
    Envelope.threshold (7/18) ((l:ℝ)/r) ≤ (cut r l:ℝ)/r + 1/(r:ℝ) := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  have hd : 7*(r-l)/2*2 ≤ 7*(r-l) := Nat.div_mul_le_self _ _
  have ht : 7*(r-l) < 7*(r-l)/2*2+2 := Nat.lt_div_mul_add (by decide)
  have hm : 7*((r:ℝ)-l) < ((7*(r-l)/2:ℕ):ℝ)*2+2 := by
    rw [← Nat.cast_sub hl]
    exact_mod_cast ht
  have hn : ((7*(r-l)/2:ℕ):ℝ)*2 ≤ 7*((r:ℝ)-l) := by
    rw [← Nat.cast_sub hl]
    exact_mod_cast hd
  unfold cut Envelope.threshold
  rw [Nat.cast_min,← min_div_div_right hp.le]
  constructor
  · refine min_le_min le_rfl ?_
    field_simp
    linarith
  rw [← min_add_add_right]
  refine min_le_min (le_add_of_nonneg_right (by positivity)) ?_
  field_simp
  linarith

lemma degree (hr : 1 ≤ r) (hl : l ≤ r) (ht : t ≤ cut r l) :
    2*(((l-t)*(2*r-l+t):ℕ):ℝ) + 29/18*(saving l (2*r-l) t:ℝ)+31 +
      expon l (cut r l) t ≤ Limit.width r := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  have he := cut_eq hl hr
  have h₁ := rounded_bound (by norm_num : (7:ℝ)/18 ≤ 7/18) (by norm_num) hp
    (by positivity : 0 ≤ (l:ℝ)/r) ((div_le_one hp).mpr (by exact_mod_cast hl))
    (by positivity : 0 ≤ (t:ℝ)/r) (by positivity) he.1 he.2
  rw [exact_peak.1] at h₁
  unfold budget at h₁
  field_simp at h₁
  have h₂ : 435*(r:ℝ)^2 < ((435*r^2/278:ℕ):ℝ)*278+278 := by
    exact_mod_cast (Nat.lt_div_mul_add (a := 435*r^2) (b := 278) (by decide))
  have ht' := ht.trans (cut_le _ _)
  have hu : l ≤ 2*r-l := by omega
  unfold expon saving Limit.width
  rw [Nat.cast_mul,Nat.cast_sub ht',Nat.cast_add,Nat.cast_sub (by omega : l ≤ 2*r)]
  rw [Nat.cast_mul t,Nat.cast_add,Nat.cast_sub hu,Nat.cast_sub (by omega : l ≤ 2*r)]
  push_cast
  linarith only [h₁,h₂]

lemma mesh_sum (l m n : ℕ) (hm : m ≤ n) :
    (∑ i ∈ Ico m n, (((i+1:ℕ):ℝ)-l)) =
      ((n:ℝ)^2+n-(m:ℝ)^2-m)/2-(l:ℝ)*(n-m) := by
  induction n, hm using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [sum_Ico_succ_top h,ih]
    push_cast
    ring

lemma size_exact {q : ℝ} (hq : 0 < q) (hm : m ≤ l) (t : ℕ) :
    size q l m t = q ^ expon l m t := by
  have hn (i : ℕ) : node q l i = q ^ ((i:ℝ)-l) := by
    rw [node,Real.rpow_sub hq,Real.rpow_natCast,Real.rpow_natCast]
  unfold size
  simp_rw [hn]
  rw [← Real.rpow_mul_natCast hq.le,← Real.rpow_sum_of_pos hq,
    ← Real.rpow_add hq,mesh_sum _ _ _ hm]
  unfold expon
  congr 1
  ring

lemma local_dim (hl : l ≤ r) : l*(2*r-l) ≤ Limit.dim r := by
  have hh : l*(2*r-l) + l*l = l*(2*r) := by rw [← Nat.left_distrib,Nat.sub_add_cancel (by omega)]
  have h₂ : (l:ℤ)*(2*r) ≤ (r:ℤ)^2+(l:ℤ)*(l:ℤ) := by
    nlinarith only [sq_nonneg ((r:ℤ)-(l:ℤ))]
  have he : l*(2*r) ≤ r^2+l*l := by exact_mod_cast h₂
  unfold Limit.dim
  omega

lemma local_saving (hl : l ≤ r) (ht : t ≤ l) : saving l (2*r-l) t ≤ Limit.dim r := by
  refine le_trans ?_ (local_dim hl)
  unfold saving
  exact Nat.mul_le_mul ht (by omega)

theorem layer_fee (hq : 11 ≤ q) (hr : 1 ≤ r) (hl : l ≤ r) (ht : t ≤ cut r l) :
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (a : ℝ),
      q^(saving l (2*r-l) t) ≤ Fintype.card D ∧ 0 ≤ a ∧ HalfCost (eye (ι := D)) a ∧
        fee q l (2*r-l) (cut r l) t (Blocks.width q (Limit.dim r)) a ≤
          Blocks.price (Limit.dim r) * (q:ℝ)^(Limit.width r) := by
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
  have hp : 0 < (q:ℝ) := by linarith
  have hs := local_saving hl (ht.trans (cut_le _ _))
  obtain ⟨D,ft,de,a,h₁,h₂,h₃,h₄⟩ := Blocks.cost hq hs
    (size_pos hq' l (cut r l) t).le ((l-t)*(2*r-l+t))
  refine ⟨D,ft,de,a,h₁,h₂,h₃,h₄.trans ?_⟩
  rw [size_exact hp (cut_le _ _),mul_assoc,← Real.rpow_add hp,
    ← Real.rpow_natCast (q:ℝ) (Limit.width _)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith)
    (degree hr hl ht)) (Blocks.price_nn _)

end CondensedDeep.Degree
