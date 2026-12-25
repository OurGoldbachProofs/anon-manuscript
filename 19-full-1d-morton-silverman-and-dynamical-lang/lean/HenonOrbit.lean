import HenonEscape
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! Bilateral orbits with variable degrees. The positive logarithm is
log(max 1 |x|), also at x = 0. -/
namespace Henon

open Filter Topology

def Rise (d : ℕ) (T X Y : ℝ) : Prop :=
  X < Y ∧ d * X - T ≤ Y ∧ Y ≤ d * X + T

def Directed (X : ℤ → ℝ) (d : ℤ → ℕ) (T : ℝ) : Prop :=
  ∀ i, T < X i → X (i - 1) ≤ X i → Rise (d i) T (X i) (X (i + 1))

structure Scale (d : ℤ → ℕ) (w : ℤ → ℝ) : Prop where
  degree : ∀ i, 2 ≤ d i
  pos : ∀ i, 0 < w i
  scale : ∀ i, w (i + 1) = w i * d i

variable {X w : ℤ → ℝ} {d : ℤ → ℕ} {T G : ℝ}

theorem startRay (h : Directed X d T) (hw : Scale d w) (ht : 0 ≤ T)
    {i : ℤ} (hi : T < X i) (hp : X (i-1) ≤ X i) :
    Ray (fun n => X (i + n)) (fun n => d (i + n)) (fun n => w (i + n)) T := by
  refine ⟨ht, by simpa using hi, fun n => ?_, fun n => hw.pos _, fun n => ?_, ?_⟩
  · exact_mod_cast hw.degree _
  · simp only [Nat.cast_add, Nat.cast_one, ← add_assoc, hw.scale]
  · intro n hn hc
    have he : X (i + n - 1) ≤ X (i + n) := by
      rcases hc with rfl | hc
      · simpa using hp
      cases n with
      | zero => simpa using hp
      | succ n =>
        have hh := (hc n rfl).le
        simpa only [Nat.cast_succ, ← add_assoc, add_sub_cancel_right] using hh
    simpa only [Rise, Nat.cast_add, Nat.cast_one, ← add_assoc] using h _ hn he

theorem shiftLimit {f : ℤ → ℝ} {i : ℤ}
    (h : Tendsto (fun n : ℕ => f (i + n)) atTop (𝓝 G)) (j : ℤ) :
    Tendsto (fun n : ℕ => f (j + n)) atTop (𝓝 G) := by
  apply (tendsto_add_atTop_iff_nat (i - j).toNat).mp
  have ht := (tendsto_add_atTop_iff_nat (j - i).toNat).mpr h
  exact ht.congr (fun n => congrArg f (by omega))

/-- If no ray starts, every forward coordinate lies below the initial
box size. Exponential growth of the scale then forces limit zero. -/
theorem boundedLimit (hw : Scale d w) (hX : ∀ i, 0 ≤ X i) (ht : 0 ≤ T)
    (hn : ¬∃ i : ℤ, T < X i ∧ X (i-1) ≤ X i) :
    Tendsto (fun n : ℕ => X (0 + n) / w (0 + n)) atTop (𝓝 0) := by
  have hle (n : ℕ) : X n ≤ max T (X 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      by_cases he : X (↑n + 1) ≤ T
      · exact he.trans (le_max_left _ _)
      have hl : X (↑n + 1) < X n := by
        by_contra! hx
        exact hn ⟨↑n + 1, lt_of_not_ge he, by simpa using hx⟩
      exact hl.le.trans ih
  have hpow (n : ℕ) : 2 ^ n * w 0 ≤ w n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_right_comm, Nat.cast_succ, hw.scale]
      exact mul_le_mul ih (by exact_mod_cast hw.degree _) (by norm_num) (hw.pos _).le
  have hp : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have he := hp.mul_const (max T (X 0) / w 0)
  rw [zero_mul] at he
  refine squeeze_zero (fun n => div_nonneg (hX _) (hw.pos _).le) (fun n => ?_) he
  rw [zero_add, div_pow, one_pow, div_mul_div_comm, one_mul]
  exact (div_le_div_of_nonneg_right (hle n) (hw.pos _).le).trans
    (div_le_div_of_nonneg_left (ht.trans (le_max_left _ _))
      (mul_pos (by positivity) (hw.pos 0)) (hpow n))

def LocalLimit (X w : ℤ → ℝ) (G : ℝ) : Prop :=
  ∀ i : ℤ, Tendsto (fun n : ℕ => X (i + n) / w (i + n)) atTop (𝓝 G)

theorem directedLimit (h : Directed X d T) (hw : Scale d w)
    (hX : ∀ i, 0 ≤ X i) (ht : 0 ≤ T) :
    ∃ G, 0 ≤ G ∧ LocalLimit X w G := by
  by_cases he : ∃ i : ℤ, T < X i ∧ X (i-1) ≤ X i
  · obtain ⟨i, hi, hp⟩ := he
    obtain ⟨g, hg, _⟩ := limitExists (startRay h hw ht hi hp)
    exact ⟨g, ge_of_tendsto hg (Eventually.of_forall fun _ =>
      div_nonneg (hX _) (hw.pos _).le), shiftLimit (f := fun j => X j / w j) (i := i) hg⟩
  exact ⟨0, le_rfl, shiftLimit (f := fun j => X j / w j) (i := 0) (boundedLimit hw hX ht he)⟩

theorem bilateral (h : Directed X d T) (h' : Directed (fun i => X (-i)) (fun i => d (-i)) T)
    {v : ℤ → ℝ} (hw : Scale d w) (hv : Scale (fun i => d (-i)) v)
    (hX : ∀ i, 0 ≤ X i) (ht : 0 ≤ T) :
    ∃ P M, 0 ≤ P ∧ 0 ≤ M ∧ LocalLimit X w P ∧ LocalLimit (fun j => X (-j)) v M ∧
      ∀ i, X i ≤ T + max (w i) (v (1-i)) * (P + M) := by
  obtain ⟨P, hp, lp⟩ := directedLimit h hw hX ht
  obtain ⟨M, hm, lm⟩ := directedLimit h' hv (fun _ => hX _) ht
  refine ⟨P,M,hp,hm,lp,lm,fun i => H1 hp hm ((hw.pos i).le.trans (le_max_left _ _)) ?_⟩
  intro hi
  rcases le_total (X (i-1)) (X i) with he | he
  · refine ⟨_,_,_,startRay h hw ht hi he, by simp, ?_, Or.inl (lp i)⟩
    simp
  · have he₁ : T < X (-(1-i)) := by rw [show -(1-i) = i-1 by omega]; exact hi.trans_le he
    have he₂ : X (-(1-i-1)) ≤ X (-(1-i)) := by
      rw [show -(1-i-1) = i by omega, show -(1-i) = i-1 by omega]
      exact he
    refine ⟨_,_,_,startRay h' hv ht (i := 1-i) he₁ he₂, ?_, ?_, Or.inr (lm _)⟩
    · simpa only [Nat.cast_zero, add_zero, show -(1-i) = i-1 by omega] using he
    · simp

section Coordinate
variable {K : Type*} [Field K] (av : AbsoluteValue K ℝ)

noncomputable def localLog (x : K) : ℝ := Real.log (max 1 (av x))

theorem log_compare {x y : K} {L : ℝ} (hL : 1 ≤ L)
    (hx : Real.log L < localLog av x) (hy : localLog av y ≤ localLog av x) :
    L < av x ∧ av y ≤ av x := by
  have h₁ (u : K) : 0 < max 1 (av u) := zero_lt_one.trans_le (le_max_left _ _)
  have hr := (Real.log_lt_log_iff (zero_lt_one.trans_le hL) (h₁ x)).mp hx
  have he := (Real.log_le_log_iff (h₁ y) (h₁ x)).mp hy
  have ht : L < av x := (lt_max_iff.mp hr).resolve_left hL.not_gt
  rw [max_eq_right (hL.trans ht.le)] at he
  exact ⟨ht, (le_max_right _ _).trans he⟩

theorem log_rise {x y : K} {L B : ℝ} {n : ℕ}
    (hb : 0 < B) (hl : B ≤ L) (hx : 1 ≤ av x)
    (he : av x < av y ∧ av x ^ n / B ≤ av y ∧ av y ≤ B * av x ^ n) :
    Rise n (Real.log L) (localLog av x) (localLog av y) := by
  have hp := zero_lt_one.trans_le hx
  have hy := hx.trans he.1.le
  have h₁ := Real.log_le_log (div_pos (pow_pos hp n) hb) he.2.1
  have h₂ := Real.log_le_log (hp.trans he.1) he.2.2
  have h₃ := Real.log_le_log hb hl
  rw [Real.log_div (pow_pos hp n).ne' hb.ne', Real.log_pow] at h₁
  rw [Real.log_mul hb.ne' (pow_pos hp n).ne', Real.log_pow] at h₂
  unfold Rise localLog
  rw [max_eq_right hx, max_eq_right hy]
  exact ⟨Real.log_lt_log hp he.1, by linarith only [h₁,h₃], by linarith only [h₂,h₃]⟩

theorem log_step {x y a : K} {R A L : ℝ} {n : ℕ} {c : ℕ → K}
    (hn : 2 ≤ n) (hR : 1 ≤ R) (hA : 1 ≤ A) (ha : a ≠ 0)
    (ha₁ : av a ≤ A) (ha₂ : av a⁻¹ ≤ A) (hc : ∀ i < n - 1, av (c i) ≤ R ^ (n - i))
    (hL : 1 ≤ L) (hT : (IsNonarchimedean av ∧ A ^ 2 * R ≤ L) ∨
      16 * ((n : ℝ) + 1) * A ^ 2 * R ≤ L)
    (hx : Real.log L < localLog av x) (hy : localLog av y ≤ localLog av x) :
    let p := centered n c x
    Rise n (Real.log L) (localLog av x) (localLog av (p - a * y)) ∧
      Rise n (Real.log L) (localLog av x) (localLog av (a⁻¹ * (p - y))) := by
  obtain ⟨ht, hy'⟩ := log_compare av hL hx hy
  have h₀ := hL.trans ht.le
  rcases hT with ⟨hfin,hbound⟩ | hbound
  · have hab := (radius_controls hR hA).2.trans hbound
    obtain ⟨h,k⟩ := escape_finite av hfin hn hR hA ha ha₁ ha₂ hc (hbound.trans_lt ht) hy'
    exact ⟨log_rise av (zero_lt_one.trans_le hA) hab h₀ h,
      log_rise av (zero_lt_one.trans_le hA) hab h₀ k⟩
  · have hab : 4 * A ≤ L := by
      have := (arch_threshold hR hA (show 16 * ((n : ℝ) + 1) * A ^ 2 * R < L + 1 by
        linarith only [hbound])).2
      linarith only [this, hA]
    have hb : 0 < 4 * A := by linarith only [hA]
    obtain ⟨h,k⟩ := escape_arch av hn hR hA ha ha₁ ha₂ hc (hbound.trans_lt ht) hy'
    exact ⟨log_rise av hb hab h₀ h, log_rise av hb hab h₀ k⟩

/-- A single constant L bounds the escape thresholds of all phases.
The two scales use increasing time on each of the two rays. -/
theorem orbit_bound {x a : ℤ → K} {c : ℤ → ℕ → K} {R A L : ℝ} {v : ℤ → ℝ}
    (hw : Scale d w) (hv : Scale (fun i => d (-i)) v)
    (hR : 1 ≤ R) (hA : 1 ≤ A) (ha : ∀ i, a i ≠ 0)
    (ha₁ : ∀ i, av (a i) ≤ A) (ha₂ : ∀ i, av (a i)⁻¹ ≤ A)
    (hc : ∀ j i, i < d j - 1 → av (c j i) ≤ R ^ (d j - i))
    (hL : 1 ≤ L) (hT : ∀ i, (IsNonarchimedean av ∧ A ^ 2 * R ≤ L) ∨
      16 * ((d i : ℝ) + 1) * A ^ 2 * R ≤ L)
    (he : ∀ i, centered (d i) (c i) (x i) = x (i + 1) + a i * x (i - 1)) :
    ∃ P M, 0 ≤ P ∧ 0 ≤ M ∧ LocalLimit (fun i => localLog av (x i)) w P ∧
      LocalLimit (fun i => localLog av (x (-i))) v M ∧
      ∀ i, localLog av (x i) ≤ Real.log L + max (w i) (v (1-i)) * (P + M) := by
  let Y := fun i => localLog av (x i)
  have hf : Directed Y d (Real.log L) := by
    intro i hi hz
    have hk := (log_step av (hw.degree i) hR hA (ha i) (ha₁ i) (ha₂ i)
      (hc i) hL (hT i) hi hz).1
    rw [he, add_sub_cancel_right] at hk
    exact hk
  have hb : Directed (fun j => Y (-j)) (fun j => d (-j)) (Real.log L) := by
    intro j hi hz
    dsimp only at hz ⊢
    rw [show -(j-1) = -j + 1 by omega] at hz
    have hk := (log_step av (hw.degree (-j)) hR hA (ha (-j)) (ha₁ _) (ha₂ _)
      (hc _) hL (hT _) hi hz).2
    rw [he, add_sub_cancel_left, inv_mul_cancel_left₀ (ha _)] at hk
    rw [show -(j+1) = -j - 1 by omega]
    exact hk
  exact bilateral hf hb hw hv (fun _ => Real.log_nonneg (le_max_left _ _)) (Real.log_nonneg hL)
end Coordinate

/-- Normalize at phase zero. Negative indices use reciprocal products. -/
noncomputable def normWeight (d : ℤ → ℕ) (i : ℤ) : ℝ :=
  (∏ j ∈ Finset.range i.toNat, (d j : ℝ)) /
  (∏ j ∈ Finset.range (-i).toNat, (d (-↑j-1) : ℝ))

theorem normalized_scale (hd : ∀ i, 2 ≤ d i) : Scale d (normWeight d) := by
  have hp (j : ℤ) : (0 : ℝ) < d j := by exact_mod_cast (show 0 < d j by have := hd j; omega)
  refine ⟨hd, fun _ => div_pos (Finset.prod_pos fun _ _ => hp _)
    (Finset.prod_pos fun _ _ => hp _), fun i => ?_⟩
  unfold normWeight
  by_cases hi : 0 ≤ i
  · rw [show (i+1).toNat = i.toNat + 1 by omega, Finset.prod_range_succ,
      show (↑i.toNat : ℤ) = i by omega, show (-(i+1)).toNat = 0 by omega,
      show (-i).toNat = 0 by omega]
    simp
  rw [show (i+1).toNat = 0 by omega, show i.toNat = 0 by omega,
    show (-i).toNat = (-(i+1)).toNat + 1 by omega, Finset.prod_range_succ,
    show (-(↑(-(i+1)).toNat : ℤ) - 1) = i by omega]
  rw [← div_div, div_mul_cancel₀ _ (hp i).ne']

theorem weight_le {D : ℕ} (hd : ∀ i, 2 ≤ d i) (hu : ∀ i, d i ≤ D)
    {i : ℤ} {k : ℕ} (hi : i.toNat ≤ k) : normWeight d i ≤ (D : ℝ) ^ k := by
  have hp (j : ℤ) : (1 : ℝ) ≤ d j := by exact_mod_cast (show 1 ≤ d j by have := hd j; omega)
  have hD : (1 : ℝ) ≤ D := (hp 0).trans (by exact_mod_cast hu 0)
  have hlo (n : ℕ) : 1 ≤ ∏ j ∈ Finset.range n, (d (-↑j-1) : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ]
      exact one_le_mul_of_one_le_of_one_le ih (hp _)
  have hhi (n : ℕ) : ∏ j ∈ Finset.range n, (d j : ℝ) ≤ (D : ℝ) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, pow_succ]
      exact mul_le_mul ih (by exact_mod_cast hu n) (by positivity) (by positivity)
  unfold normWeight
  exact le_trans (div_le_self (by positivity) (hlo _))
    ((hhi _).trans (pow_le_pow_right₀ hD hi))

theorem orbit_H1 {K : Type*} [Field K] (av : AbsoluteValue K ℝ)
    {x a : ℤ → K} {c : ℤ → ℕ → K} {R A L : ℝ} {D : ℕ}
    (hd : ∀ i, 2 ≤ d i) (hu : ∀ i, d i ≤ D)
    (hR : 1 ≤ R) (hA : 1 ≤ A) (ha : ∀ i, a i ≠ 0)
    (ha₁ : ∀ i, av (a i) ≤ A) (ha₂ : ∀ i, av (a i)⁻¹ ≤ A)
    (hc : ∀ j i, i < d j - 1 → av (c j i) ≤ R ^ (d j - i))
    (hL : 1 ≤ L) (hT : ∀ i, (IsNonarchimedean av ∧ A ^ 2 * R ≤ L) ∨
      16 * ((d i : ℝ) + 1) * A ^ 2 * R ≤ L)
    (he : ∀ i, centered (d i) (c i) (x i) = x (i + 1) + a i * x (i - 1)) :
    ∃ P M, 0 ≤ P ∧ 0 ≤ M ∧ LocalLimit (fun i => localLog av (x i)) (normWeight d) P ∧
      LocalLimit (fun i => localLog av (x (-i))) (normWeight (fun j => d (-j))) M ∧
      ∀ i, localLog av (x i) ≤ Real.log L + (D : ℝ) ^ (i.natAbs + 1) * (P + M) := by
  have hrev : ∀ i, 2 ≤ d (-i) := fun i => hd _
  obtain ⟨P,M,hp,hm,lp,lm,h⟩ := orbit_bound av (normalized_scale hd) (normalized_scale hrev)
    hR hA ha ha₁ ha₂ hc hL hT he
  refine ⟨P,M,hp,hm,lp,lm,fun i => (h i).trans ?_⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (max_le (weight_le hd hu (by omega)) (weight_le hrev (fun _ => hu _) (by omega)))
      (add_nonneg hp hm))

#print axioms normalized_scale
#print axioms weight_le
#print axioms orbit_H1
#print axioms startRay
#print axioms shiftLimit
#print axioms boundedLimit
#print axioms directedLimit
#print axioms bilateral
#print axioms log_compare
#print axioms log_rise
#print axioms log_step
#print axioms orbit_bound
end Henon
