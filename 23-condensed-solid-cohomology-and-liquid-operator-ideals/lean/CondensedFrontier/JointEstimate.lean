import CondensedFrontier.JointGap

/-! A finite obstruction to scalar absolute projections.  All coordinates
in a block are tested with the same perturbation of the coordinate basis. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace CondensedFrontier.Joint
open Finset

def bill (p : ℝ) (m : ℕ) (z : ℝ) : ℝ := (m:ℝ)^(1-p) * z^p

lemma jensen {α : Type*} {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (s : Finset α) (f : α → ℝ) (hn : ∀ i, 0 ≤ f i)
    {z : ℝ} (hz : ∑ i ∈ s, f i ≤ z) :
    ∑ i ∈ s, f i ^ p ≤ bill p s.card z := by
  have hn' : 0 ≤ ∑ i ∈ s, f i := sum_nonneg fun i _ => hn i
  have hz' := hn'.trans hz
  by_cases h : s.card = 0
  · rw [card_eq_zero.mp h,sum_empty]
    unfold bill
    positivity
  have hpos : 0 < (s.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have hsum : (∑ _i ∈ s, (s.card:ℝ)⁻¹) = 1 := by
    rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ hpos.ne']
  have hmean := (Real.concaveOn_rpow hp.le hp').le_map_sum (p := f)
    (fun _ _ => inv_nonneg.mpr hpos.le) hsum (fun i _ => hn i)
  simp only [smul_eq_mul,← div_eq_inv_mul,← sum_div] at hmean
  unfold bill
  rw [Real.rpow_sub hpos,Real.rpow_one]
  rw [Real.div_rpow hn' hpos.le] at hmean
  apply (div_le_div_iff_of_pos_right hpos).mp
  refine hmean.trans ?_
  have hzpow := Real.rpow_le_rpow hn' hz hp.le
  rw [show (s.card:ℝ)/(s.card:ℝ)^p * z^p / (s.card:ℝ) = z^p / (s.card:ℝ)^p by
    field_simp]
  exact div_le_div_of_nonneg_right hzpow (by positivity)

variable {I J : Type*} [Fintype I]

def edge (x y v : I → ℝ) : ℝ := |x ⬝ᵥ v| * |y ⬝ᵥ v|

def energy (v : I → ℝ) : ℝ := ∑ i, (v i)^2

lemma coord_le (i : I) (v : I → ℝ) : v i ^ 2 ≤ energy v :=
  single_le_sum (f := fun j => v j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)

variable [DecidableEq I]

def trial (d : I → I → ℝ) (i : I) : I → ℝ := Pi.single i 1 - d i

lemma eval_trial (x : I → ℝ) (d : I → I → ℝ) (i : I) :
    x ⬝ᵥ trial d i = x i - x ⬝ᵥ d i := by
  rw [trial,dotProduct_sub,dotProduct_single,mul_one]

lemma trial_mass {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (d : I → I → ℝ) (i : I) :
    1/4 ≤ energy (d i) + (energy (trial d i))^p := by
  have he : 0 ≤ energy (d i) := (sq_nonneg _).trans (coord_le i _)
  have ht := coord_le i (trial d i)
  rw [trial,Pi.sub_apply,Pi.single_eq_same] at ht
  by_cases h : 1/4 ≤ energy (d i)
  · exact h.trans (le_add_of_nonneg_right
      (Real.rpow_nonneg ((sq_nonneg _).trans ht) _))
  have hk : 1/4 ≤ energy (trial d i) := by
    change (1:ℝ)/4 ≤ energy (Pi.single i 1 - d i)
    linarith only [ht,h,coord_le i (d i),sq_nonneg (1-2*d i i)]
  have hh : (1/4:ℝ) ≤ (1/4:ℝ)^p := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 1/4) (by norm_num) hp'
  exact (hh.trans (Real.rpow_le_rpow (by norm_num) hk hp.le)).trans
    (le_add_of_nonneg_left he)

def direct (x y : J → I → ℝ) (d : I → I → ℝ) (s : Finset J) : ℝ :=
  ∑ j ∈ s, ∑ i, |x j ⬝ᵥ trial d i| * |y j i|

def moved (x y : J → I → ℝ) (d : I → I → ℝ) (s : Finset J) : ℝ :=
  ∑ j ∈ s, ∑ i, |x j ⬝ᵥ trial d i| * |y j ⬝ᵥ d i|

lemma unchanged {x y : J → I → ℝ} {d : I → I → ℝ} {s : Finset J}
    (h : ∀ j ∈ s, ∀ i, y j ⬝ᵥ d i = 0) : moved x y d s = 0 := by
  exact sum_eq_zero fun j hj => sum_eq_zero fun i _ => by rw [h j hj,abs_zero,mul_zero]

lemma aggregate {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (s : Finset J) (x y : J → I → ℝ) (d : I → I → ℝ) :
    ∑ j ∈ s, ∑ i, (edge (x j) (y j) (trial d i))^p ≤
    bill p (s.card * Fintype.card I) (direct x y d s + moved x y d s) := by
  let f (a : J × I) := edge (x a.1) (y a.1) (trial d a.2)
  have hf (a) : 0 ≤ f a := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hs : ∑ a ∈ s ×ˢ (univ : Finset I), f a ≤ direct x y d s + moved x y d s := by
    rw [sum_product,direct,moved,← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    simp only [f,edge,eval_trial,← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
  have hj := jensen hp hp' _ f hf hs
  rw [sum_product,card_product,card_univ] at hj
  exact hj

end CondensedFrontier.Joint
