import AffineShiftedStrip.LocalDensity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AffineShiftedStrip
open Finset

namespace Singular
open scoped Classical

def baseline (Q : ℝ) := 1 - 1 / (Q-1)^2
def ratio (Q : ℝ) := Q/(Q-1)

/-- b and x record divisibility at the given place. -/
def factor (Q : ℝ) (b x : Prop) :=
  if b then (if x then 0 else ratio Q) else if x then ratio Q else baseline Q

def allowed (Q : ℝ) (b x : Prop) : ℝ :=
  if b then (if x then 0 else Q-1) else if x then Q-1 else Q-2

theorem normalize (Q : ℝ) (hQ : 2 ≤ Q) (b x : Prop) :
    allowed Q b x / Q / (1 - 1/Q)^2 = factor Q b x := by
  have hp : 0 < Q := by linarith
  have hm : 0 < Q-1 := by linarith
  have ht : 0 < 1-1/Q := sub_pos.mpr ((div_lt_one hp).mpr (by linarith))
  have e : 1-1/Q = (Q-1)/Q := by field_simp
  rw [e]
  unfold allowed factor ratio baseline
  split_ifs <;> field_simp <;> ring

theorem density_factor {R : Type*} [CommRing R] [IsLocalRing R]
    [Fintype (IsLocalRing.ResidueField R)] (t : R) :
    Affine.density t = factor (Affine.size R) False (IsLocalRing.residue R t = 0) := by
  have hQ : 2 ≤ Affine.size R := by
    unfold Affine.size
    exact_mod_cast Fintype.one_lt_card (α := IsLocalRing.ResidueField R)
  have hp : 0 < Affine.size R := by linarith
  rw [← normalize _ hQ]
  unfold Affine.density Affine.hit allowed
  split_ifs <;> first | contradiction | congr 1; field_simp; ring

theorem ratio_ge {Q : ℝ} (h : 2 ≤ Q) : 1 ≤ ratio Q :=
  (le_div_iff₀ (by linarith : 0 < Q-1)).mpr (by linarith)

theorem base_range {Q : ℝ} (h : 2 ≤ Q) : 0 ≤ baseline Q ∧ baseline Q ≤ 1 := by
  unfold baseline
  have hm : 1 ≤ (Q-1)^2 := by nlinarith only [h,sq_nonneg (Q-2)]
  exact ⟨sub_nonneg.mpr ((div_le_one (by linarith)).mpr hm),sub_le_self _ (by positivity)⟩

theorem base_pos {Q : ℝ} (h : 2 < Q) : 0 < baseline Q := by
  have hm : 1 < (Q-1)^2 := by nlinarith only [h,sq_nonneg (Q-2)]
  exact sub_pos.mpr ((div_lt_one (by linarith : 0 < (Q-1)^2)).mpr hm)

theorem base_adjust {Q : ℝ} (h : 2 < Q) :
    baseline Q * ((Q-1)/(Q-2)) = ratio Q := by
  unfold baseline ratio
  have hl : 0 < Q-2 := by linarith
  have hm : 0 < Q-1 := by linarith
  field_simp
  ring

variable {ι : Type*} [Fintype ι]

def S (Q : ι → ℝ) (b x : ι → Prop) := ∏ i, factor (Q i) (b i) (x i)
def normPhi (Q : ι → ℝ) (h : ι → Prop) :=
  ∏ i, if h i then ratio (Q i) else 1
def ordinary (Q : ι → ℝ) (h : ι → Prop) := S Q (fun _ => False) h
def twos (Q : ι → ℝ) := univ.filter fun i => Q i = 2
def missing (Q : ι → ℝ) (h : ι → Prop) := ((twos Q).filter fun i => ¬ h i).card
def primeConstant (Q : ι → ℝ) := ∏ i, if Q i = 2 then 1 else baseline (Q i)

def correction (Q : ℝ) (h : Prop) := if Q = 2 then 1 else if h then (Q-1)/(Q-2) else 1

def B (Q : ι → ℝ) (h : ι → Prop) :=
  2 ^ (twos Q).card * primeConstant Q * ∏ i, correction (Q i) (h i)

theorem crt (Q : ι → ℝ) (hQ : ∀ i, 2 ≤ Q i) (b x : ι → Prop) :
    (∏ i, allowed (Q i) (b i) (x i)) / (∏ i, Q i) /
      (∏ i, (1 - 1 / Q i))^2 = S Q b x := by
  rw [← prod_div_distrib,← prod_pow,← prod_div_distrib]
  exact prod_congr rfl fun i _ => normalize _ (hQ i) _ _

theorem two_product (Q : ι → ℝ) :
    (2:ℝ) ^ (twos Q).card = ∏ i, if Q i = 2 then (2:ℝ) else 1 := by
  rw [← prod_filter]
  simp [twos]

theorem missing_zero (Q : ι → ℝ) (h : ι → Prop) :
    missing Q h = 0 ↔ ∀ i, Q i = 2 → h i := by
  simp [missing,card_eq_zero,Finset.ext_iff,twos]

theorem admissibility (Q : ι → ℝ) (hQ : ∀ i, 2 ≤ Q i) (h : ι → Prop) :
    ordinary Q h = if missing Q h = 0 then B Q h else 0 := by
  unfold ordinary S
  split
  next hm =>
    unfold B primeConstant
    rw [two_product, ← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    by_cases hi : Q i = 2
    · have hh := (missing_zero Q h).mp hm i hi
      norm_num [factor,correction,ratio,hi,hh]
    · have hq := lt_of_le_of_ne (hQ i) (Ne.symm hi)
      by_cases hh : h i
      · simp [factor,correction,hi,hh,base_adjust hq]
      · simp [factor,correction,hi,hh]
  next hm =>
    rw [missing_zero] at hm
    push Not at hm
    obtain ⟨i,hi,hh⟩ := hm
    exact prod_eq_zero (mem_univ i) (by norm_num [factor,baseline,hi,hh])

theorem constant_pos (Q : ι → ℝ) (hQ : ∀ i, 2 ≤ Q i) : 0 < primeConstant Q := by
  apply prod_pos
  intro i _
  split
  · exact zero_lt_one
  · exact base_pos (lt_of_le_of_ne (hQ i) (Ne.symm ‹_›))

theorem correction_ge {Q : ℝ} (hq : 2 ≤ Q) (h : Prop) : 1 ≤ correction Q h := by
  unfold correction
  split_ifs
  · exact le_rfl
  · apply (le_div_iff₀ (by grind : 0 < Q-2)).mpr
    linarith
  · exact le_rfl

theorem binary_lower (Q : ι → ℝ) (hQ : ∀ i, 2 ≤ Q i)
    (ht : (twos Q).card = 2) (h : ι → Prop) (ha : missing Q h = 0) :
    4 * primeConstant Q ≤ ordinary Q h := by
  rw [admissibility _ hQ, ite_eq_left ha,B,ht]
  norm_num
  have hp := constant_pos _ hQ
  exact le_mul_of_one_le_right (by positivity)
    (one_le_prod₀ fun i _ => correction_ge (hQ i) _)

theorem upper (Q : ι → ℝ) (hQ : ∀ i, 2 ≤ Q i) (h : ι → Prop) :
    ordinary Q h ≤ normPhi Q h := by
  unfold ordinary S normPhi
  apply prod_le_prod₀
  · intro i _
    have hr := ratio_ge (hQ i)
    have hb := (base_range (hQ i)).1
    simp only [factor,ite_false]
    split <;> linarith
  · intro i _
    simp only [factor,ite_false]
    split
    · exact le_rfl
    · exact (base_range (hQ i)).2

/-- Here x is the support of hC. The last condition is the divisibility forced by
    the two linear places missing from hc. -/
theorem slope_lower (Q : ι → ℝ) (hQ : ∀ i, 2 ≤ Q i)
    (h c x : ι → Prop) (hx : ∀ i, h i → x i) (hcop : ∀ i, c i → ¬ x i)
    (hlin : ∀ i, Q i = 2 → ¬ c i → x i) :
    primeConstant Q * normPhi Q h * normPhi Q c ≤ S Q c x := by
  unfold primeConstant normPhi S
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_le_prod₀
  · intro i _
    have hr := ratio_ge (hQ i)
    have hb := (base_range (hQ i)).1
    have hr' : 0 ≤ ratio (Q i) := by linarith
    split_ifs <;> positivity
  · intro i _
    have hr := ratio_ge (hQ i)
    have hb := (base_range (hQ i)).2
    have hr' : 0 ≤ ratio (Q i) := by linarith
    have hc := hcop i
    have hx' := hx i
    have ht := hlin i
    have hl : (if Q i = 2 then (1:ℝ) else baseline (Q i)) ≤ 1 := by split <;> first | exact hb | exact le_rfl
    by_cases hci : c i
    · have hn := hc hci
      have hni : ¬ h i := fun e => hn (hx' e)
      simp only [factor,hci,hn,hni,ite_false,ite_true,mul_one]
      exact mul_le_of_le_one_left hr' hl
    by_cases hxi : x i
    · simp only [factor,hci,hxi,ite_false,ite_true,mul_one]
      by_cases hh : h i
      · rw [ite_eq_left hh]
        exact mul_le_of_le_one_left hr' hl
      · rw [ite_eq_right hh,mul_one]
        exact hl.trans hr
    · have hn : ¬h i := fun e => hxi (hx' e)
      have ht' : Q i ≠ 2 := fun e => hxi (ht e hci)
      simp [factor,ht',hn,hci,hxi]

end Singular
end AffineShiftedStrip
