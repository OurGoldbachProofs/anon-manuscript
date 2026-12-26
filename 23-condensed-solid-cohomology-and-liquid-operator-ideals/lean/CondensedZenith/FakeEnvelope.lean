import CondensedZenith.FakeThreshold

/-! The critical rank and the margins for the convolution filter,
including rectangular spaces of either orientation. -/

noncomputable section
namespace CondensedZenith.Fake.Filter
open CondensedZenith.Fake

def threshold (c : ℝ) := 2*c^2 / slope c

def dimension (c b : ℝ) := min 1 (threshold c / b)

def volume (b y : ℝ) := y+b*y*(1-y)

def gain (b x : ℝ) := b*x^2/2

def rows (c b x : ℝ) := threshold c + gain b x/c

def allowance (c b y : ℝ) := c * (volume b y - threshold c)

lemma positive {c : ℝ} (hc : 0 < c) :
    0 < threshold c ∧ threshold c < 1 := by
  have hd : 0 < slope c := by unfold slope; positivity
  unfold threshold
  exact ⟨by positivity,(div_lt_one hd).mpr (by unfold slope; linarith)⟩

lemma balances {c : ℝ} (hc : 0 < c) :
    c * threshold c = limit c ∧
    c * (1 - threshold c) = threshold c/2 + threshold c/(4*c) ∧
    1 - threshold c - threshold c/(2*c) = 1/(2*slope c) := by
  have hd : 0 < slope c := by unfold slope; positivity
  unfold threshold limit
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> unfold slope <;> ring

theorem layer {c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    0 < dimension c b ∧ dimension c b ≤ 1 ∧
      b*dimension c b < 1 ∧
      (b*dimension c b = threshold c ∨
        dimension c b = 1 ∧ b ≤ threshold c) := by
  obtain ⟨hp,ht⟩ := positive hc
  unfold dimension
  refine ⟨lt_min zero_lt_one (div_pos hp hb),min_le_left _ _,?_,?_⟩
  · have h := mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) (threshold c/b)) hb.le
    rw [mul_div_cancel₀ _ hb.ne'] at h
    exact h.trans_lt ht
  · rcases le_total (threshold c/b) 1 with h|h
    · exact Or.inl (by rw [min_eq_right h,mul_div_cancel₀ _ hb.ne'])
    · exact Or.inr ⟨min_eq_left h,by simpa using (le_div_iff₀ hb).mp h⟩

lemma interior {c b x y : ℝ} (hc : 0 < c) (hx : b*x = threshold c) :
    volume b x - rows c b x = x/(2*slope c) ∧
    allowance c b y - (rows c b x/2 - b*x*(1-y)/2) =
      (y-x)*(c*b*(1-y) + threshold c/(4*c)) ∧
    allowance c b y - gain b x =
      x*threshold c/(4*c) + (y-x)*(c*b*(1-y)+c*(1-threshold c)) := by
  obtain ⟨_,h₁,h₂⟩ := balances hc
  rw [← hx] at h₁ h₂
  unfold allowance rows volume gain
  rw [← hx]
  refine ⟨?_,?_,?_⟩
  · linear_combination x*h₂
  · linear_combination y*h₁
  · linear_combination x*h₁

theorem margins {c b x y : ℝ} (hc : 0 < c) (hb : 0 < b)
    (hx : x = dimension c b) (hl : x ≤ y) (hu : y ≤ 1) :
    c * rows c b x = limit c + gain b x ∧
    x/(2*slope c) ≤ volume b x - rows c b x ∧
    rows c b x/2 - b*x*(1-y)/2 ≤ allowance c b y ∧
    x*threshold c/(4*c) ≤ allowance c b y - gain b x := by
  have h := layer hc hb
  rw [← hx] at h
  obtain ⟨hp,ht⟩ := positive hc
  obtain ⟨he,h₁,h₂⟩ := balances hc
  refine ⟨by unfold rows; rw [mul_add,he,mul_div_cancel₀ _ hc.ne'],?_⟩
  rcases h.2.2.2 with hbx|⟨hxx,hb'⟩
  · obtain ⟨ha,hm,hr⟩ := interior (y := y) hc hbx
    have hy := sub_nonneg.mpr hu
    have hz := sub_nonneg.mpr hl
    have hq := sub_nonneg.mpr ht.le
    refine ⟨ha.ge,sub_nonneg.mp (hm.ge.trans' ?_),?_⟩
    · positivity
    · rw [hr]
      exact le_add_of_nonneg_right (by positivity)
  · have hyy : y = 1 := le_antisymm hu (hxx ▸ hl)
    rw [hxx,hyy]
    have hh := div_le_div_of_nonneg_right hb' (show 0 ≤ 2*c by positivity)
    unfold allowance rows volume gain
    refine ⟨?_,?_,?_⟩
    · linear_combination -h₂ + hh
    · linear_combination -h₁ + hh/2
    · linear_combination -h₁ + hb'/2

theorem critical_values :
    dimension 1 (2/3) = 6/7 ∧
    volume (2/3) (6/7) = 46/49 ∧ rows 1 (2/3) (6/7) = 40/49 ∧
    allowance 1 (2/3) (6/7) = 18/49 ∧ gain (2/3) (6/7) = 12/49 := by
  norm_num [dimension,threshold,slope,volume,rows,allowance,gain,min_def]

end CondensedZenith.Fake.Filter
