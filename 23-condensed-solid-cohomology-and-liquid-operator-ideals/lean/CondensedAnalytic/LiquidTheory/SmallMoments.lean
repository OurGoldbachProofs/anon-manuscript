import CondensedAnalytic.LiquidTheory.GasTensor

/-! Quantitative small-moment criterion. Dividing the ordered list into
blocks of length ceil(p^(-1/γ)) retains the sharp exponent. -/
noncomputable section
open Finset
namespace CondensedAnalytic.LiquidTheory.Spectrum
variable {ι κ : Type*} {x : ι → ℝ} {y : κ → ℝ} {q : ℕ → ℝ} {b : ℝ} {n : ℕ}
variable {C γ p : ℝ}

def mass (b γ : ℝ) (n : ℕ) := Real.exp (-(b * (n : ℝ) ^ γ))

def cost (C b γ : ℝ) := 2 * max 1 C * ∑' n, mass b γ n

lemma mass_sum (hb : 0 < b) (hg : 0 < γ) : Summable (mass b γ) := by
  rw [← summable_nat_add_iff 1]
  simpa only [stretch, mass, Nat.cast_add, Nat.cast_one, one_mul] using
    (show Summable (fun n => stretch 1 b γ n) from stretch_summable zero_le_one hb hg)

lemma cost_pos (hb : 0 < b) (hg : 0 < γ) (C : ℝ) : 0 < cost C b γ := by
  have hh : 0 < ∑' n, mass b γ n := (mass_sum hb hg).tsum_pos (fun _ =>
    (Real.exp_pos _).le) 0 (Real.exp_pos _)
  unfold cost
  positivity

lemma rank_block {L : ℕ} (hc : 0 ≤ C) (hb : 0 < b) (hg : 0 < γ)
    (hp : 0 < p) (hu : p ≤ 1) (hl : (p⁻¹ : ℝ) ^ γ⁻¹ ≤ L)
    (j k : ℕ) :
    stretch C b γ (j*L+k) ^ p ≤ max 1 C * mass b γ j := by
  have hC : C ^ p ≤ max 1 C := by
    rcases le_total C 1 with hc1|hc1
    · exact (Real.rpow_le_one hc hc1 hp.le).trans (le_max_left _ _)
    exact (Real.rpow_le_rpow_of_exponent_le hc1 hu).trans
      ((Real.rpow_one _).le.trans (le_max_right _ _))
  have hL : 1 ≤ (L : ℝ) ^ γ * p := by
    have := Real.rpow_le_rpow (by positivity) hl hg.le
    rw [Real.rpow_inv_rpow (by positivity) hg.ne'] at this
    rw [← div_le_iff₀ hp, one_div]
    exact this
  unfold stretch mass
  rw [Real.mul_rpow hc (Real.exp_pos _).le, ← Real.exp_mul, neg_mul]
  refine mul_le_mul hC (Real.exp_le_exp.mpr (neg_le_neg ?_)) (Real.exp_pos _).le (by positivity)
  push_cast
  calc
    b * (j : ℝ) ^ γ ≤ b * (j : ℝ) ^ γ * ((L : ℝ) ^ γ * p) :=
      le_mul_of_one_le_right (by positivity) hL
    _ = b * ((j : ℝ)*L) ^ γ * p := by
      rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ j) (by positivity)]
      ring
    _ ≤ _ := by gcongr; linarith [Nat.cast_nonneg (α := ℝ) k]

lemma rank_block_sum {L : ℕ} [NeZero L] (hc : 0 ≤ C) (hb : 0 < b) (hg : 0 < γ)
    (hp : 0 < p) (hu : p ≤ 1) (hl : (p⁻¹ : ℝ) ^ γ⁻¹ ≤ L) :
    ∑' n, stretch C b γ n ^ p ≤ (L : ℝ) * max 1 C * ∑' j, mass b γ j := by
  have hs : Summable (fun n => stretch C b γ n ^ p) := stretch_moment hc hb hg hp
  let e := (Nat.divModEquiv L).symm
  rw [← e.tsum_eq (fun n => stretch C b γ n ^ p)]
  have he : Summable (fun i => stretch C b γ (e i) ^ p) := hs.comp_injective e.injective
  rw [he.tsum_prod, ← tsum_mul_left]
  refine he.prod.tsum_le_tsum (fun j => ?_) ((mass_sum hb hg).mul_left _)
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _k : Fin L, max 1 C * mass b γ j :=
      sum_le_sum fun k _ => rank_block hc hb hg hp hu hl j k.val
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

theorem stretch_small_moment (hc : 0 ≤ C) (hb : 0 < b) (hg : 0 < γ)
    (hp : 0 < p) (hu : p ≤ 1) :
    ∑' n, stretch C b γ n ^ p ≤ cost C b γ * p⁻¹ ^ γ⁻¹ := by
  let w := (p⁻¹ : ℝ) ^ γ⁻¹
  have hw : 1 ≤ w := Real.one_le_rpow (one_le_inv₀ hp |>.mpr hu) (by positivity)
  have hne : NeZero ⌈w⌉₊ := ⟨Nat.ne_of_gt (Nat.one_le_ceil_iff.mpr (zero_lt_one.trans_le hw))⟩
  have hL : (⌈w⌉₊ : ℝ) ≤ 2 * w := by
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans hw)]
  apply (rank_block_sum hc hb hg hp hu (Nat.le_ceil w)).trans
  have hh : 0 ≤ ∑' n, mass b γ n := tsum_nonneg fun _ => (Real.exp_pos _).le
  unfold cost
  rw [show 2 * max 1 C * (∑' n, mass b γ n) * p⁻¹ ^ γ⁻¹ =
      2 * w * max 1 C * ∑' n, mass b γ n by unfold w; ring]
  gcongr

def Growth (x : ι → ℝ) (A γ : ℝ) := ∀ p : ℝ, 0 < p → p ≤ 1 →
  Moment x p ∧ ∑' i, x i ^ p ≤ A * p⁻¹ ^ γ⁻¹

theorem growth_of_stretch (hx : ∀ i, 0 ≤ x i) (hc : 0 ≤ C) (hb : 0 < b) (hg : 0 < γ)
    (h : Dominated x (stretch C b γ)) : Growth x (cost C b γ) γ := by
  intro p hp hu
  obtain ⟨hs,hw⟩ := h.moment hx (stretch_nonneg hc _ _) hp.le (stretch_moment hc hb hg hp)
  exact ⟨hs,hw.trans (stretch_small_moment hc hb hg hp hu)⟩

variable {A : ℝ}

lemma Growth.le (h : Growth x A γ) (hx : ∀ i, 0 ≤ x i) (i : ι) : x i ≤ A := by
  have hs := h 1 zero_lt_one le_rfl
  simp only [Moment, Real.rpow_one, inv_one, Real.one_rpow, mul_one] at hs
  exact (hs.1.le_tsum i (fun j _ => hx j)).trans hs.2

lemma Growth.bound (h : Growth x A γ) (hx : ∀ i, 0 ≤ x i) (hp : 0 < p) (hu : p ≤ 1)
    (he : A * p⁻¹ ^ γ⁻¹ ≤ (n+1 : ℝ) * Real.exp (-1)) :
    AtMost x n (Real.exp (-p⁻¹)) := by
  intro s hs
  by_contra! hc
  have ht : (n + 1 : ℝ) ≤ s.card := by exact_mod_cast hc
  obtain ⟨h₁,h₂⟩ := h p hp hu
  have h₃ := Summable.sum_le_tsum s (fun i _ => Real.rpow_nonneg (hx i) p) h₁
  have h₄ : ∑ _i ∈ s, Real.exp (-1) < ∑ i ∈ s, x i ^ p := by
    apply sum_lt_sum_of_nonempty (card_pos.mp ((Nat.zero_le n).trans_lt hc))
    intro i hi
    have := Real.rpow_lt_rpow (Real.exp_pos _).le (hs i hi) hp
    rwa [← Real.exp_mul, neg_mul, inv_mul_cancel₀ hp.ne'] at this
  rw [sum_const, nsmul_eq_mul] at h₄
  exact h₄.not_ge ((h₃.trans h₂).trans (he.trans (mul_le_mul_of_nonneg_right ht
    (Real.exp_pos _).le)))

theorem Growth.decay (h : Growth x A γ) (hx : ∀ i, 0 ≤ x i)
    (hA : 0 < A) (hg : 0 < γ) :
    Dominated x (stretch (max 1 (A * Real.exp 1)) ((A * Real.exp 1)⁻¹ ^ γ) γ) := by
  intro n
  let z : ℝ := n+1
  let E := Real.exp 1
  let p := (A * E / z) ^ γ
  have he : 0 < E := Real.exp_pos _
  have hz : 0 < z := by unfold z; positivity
  have hp : 0 < p := by unfold p; positivity
  have ht : (A * E)⁻¹ ^ γ * z ^ γ = p⁻¹ := by
    rw [← Real.mul_rpow (by positivity) hz.le, inv_mul_eq_div, ← inv_div,
      Real.inv_rpow (by positivity)]
  change AtMost x n (max 1 (A*E) * Real.exp (-((A*E)⁻¹ ^ γ * z ^ γ)))
  rw [ht]
  by_cases hu : p ≤ 1
  · have hk : A * p⁻¹ ^ γ⁻¹ ≤ z * Real.exp (-1) := by
      unfold p
      rw [Real.inv_rpow (by positivity), Real.rpow_rpow_inv (by positivity) hg.ne',
        Real.exp_neg]
      change A * (A * E / z)⁻¹ ≤ z * E⁻¹
      exact le_of_eq (by field_simp)
    exact (h.bound hx hp hu hk).mono le_rfl
      (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _))
  · have hs : A ≤ max 1 (A*E) * Real.exp (-p⁻¹) := by
      calc
        A = A * E * Real.exp (-1) := by rw [Real.exp_neg]; unfold E; field_simp
        _ ≤ _ := mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr
          (neg_le_neg (inv_le_one_of_one_le₀ (le_of_not_ge hu)))) (Real.exp_pos _).le (by positivity)
    exact of_crop ∅ (by simp) fun i _ => (h.le hx i).trans hs

theorem exponent_iff (hx : ∀ i, 0 ≤ x i) (hg : 0 < γ) :
    (∃ C b, 0 ≤ C ∧ 0 < b ∧ Dominated x (stretch C b γ)) ↔
      ∃ A, 0 < A ∧ Growth x A γ := by
  constructor
  · rintro ⟨C,b,hC,hb,h⟩
    exact ⟨cost C b γ,cost_pos hb hg _,growth_of_stretch hx hC hb hg h⟩
  · rintro ⟨A,hA,h⟩
    exact ⟨_,_,zero_le_one.trans (le_max_left _ _),by positivity,h.decay hx hA hg⟩

theorem gas_iff_growth (hx : ∀ i, 0 ≤ x i) :
    Gas x ↔ ∃ γ A, 0 < γ ∧ 0 < A ∧ Growth x A γ := by
  constructor
  · rintro ⟨C,b,γ,hC,hb,hg,h⟩
    exact ⟨γ,_,hg,cost_pos hb hg C,growth_of_stretch hx hC hb hg h⟩
  · rintro ⟨γ,A,hg,hA,h⟩
    obtain ⟨C,b,hC,hb,h⟩ := (exponent_iff hx hg).mpr ⟨A,hA,h⟩
    exact ⟨C,b,γ,hC,hb,hg,h⟩

end CondensedAnalytic.LiquidTheory.Spectrum
