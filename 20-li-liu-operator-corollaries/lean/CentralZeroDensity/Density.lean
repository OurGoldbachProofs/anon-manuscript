module

public import Mathlib

@[expose] public section

namespace CentralZeroDensity
noncomputable section

/-- One spectral factor. t = 4 κ² s² / δ². The interval is strict at σ. -/
theorem strict_root {σ t : ℝ} (hσ : 1/2 ≤ σ) (h1 : σ < 1) (ht : 0 < t) :
    (∃ q : ℝ, σ < q ∧ q < 1 ∧ t*q*(1-q) = 1) ↔ 1 < t*σ*(1-σ) := by
  constructor
  · rintro ⟨q,hq,_,he⟩
    have h := mul_pos ht (mul_pos (sub_pos.mpr hq) (show 0 < q+σ-1 by linarith))
    linarith
  · intro h
    obtain ⟨q,⟨ha,hb⟩,he⟩ := intermediate_value_Icc' (f := fun x => t*x*(1-x))
      h1.le (by fun_prop) (show (1:ℝ) ∈ Set.Icc (t*1*(1-1)) (t*σ*(1-σ)) from
        ⟨by norm_num,h.le⟩)
    change t*q*(1-q) = 1 at he
    refine ⟨q,lt_of_le_of_ne ha ?_,lt_of_le_of_ne hb ?_,he⟩
    · rintro rfl; linarith
    · rintro rfl; norm_num at he

theorem right_unique {p q t : ℝ} (hp : 1/2 < p) (hq : 1/2 < q) (ht : 0 < t)
    (a : t*p*(1-p) = 1) (b : t*q*(1-q) = 1) : p = q := by
  have h : t * (p-q) * (1-p-q) = 0 := by linarith
  rcases mul_eq_zero.mp h with h'|h'
  · exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left ht.ne')
  · linarith

/-- Singular values start at index zero. R n J is the squared HS norm.
J=0 represents the whole operator. T is the inverse squared individual threshold.
The two tail comparisons are finite-prefix min-max and pointwise decay. -/
structure Spectrum (A : Finset ℕ) (X C β : ℝ) (s R : ℕ → ℕ → ℝ)
    (T : ℕ → ℝ) (N : ℕ → ℕ) : Prop where
  threshold : ∀ n ∈ A, T n ≤ X^β
  count : ∀ n ∈ A, ∀ i, i < N n ↔ 1 < T n * (s n i)^2
  cut : ∀ n ∈ A, ∀ J k : ℕ,
    ∑ i ∈ Finset.range k, (s n (2*J+i))^2 ≤ R n J
  decay : ∀ n ∈ A, ∀ i : ℕ, |s n i| * ((i:ℝ)+1)^2 ≤ C^2

/-- η controls the endpoint error. C may include logarithms and ε losses. -/
structure Moment (A : Finset ℕ) (X C θ η : ℝ) (R : ℕ → ℕ → ℝ) : Prop where
  full : ∑ n ∈ A, R n 0 ≤ (A.card:ℝ)*C*X^(-θ)
  localHS : ∀ J : ℕ, 1 ≤ J → ∑ n ∈ A, R n J ≤
    (A.card:ℝ)*C*(X^(-θ)/(J:ℝ)^2 + X^(-η)/J)

variable {A : Finset ℕ} {X C θ η β : ℝ} {s R : ℕ → ℕ → ℝ} {T : ℕ → ℝ} {N : ℕ → ℕ}

theorem rank_count (hx : 1 ≤ X) (p : Spectrum A X C β s R T N) (J : ℕ) :
    ∑ n ∈ A, (N n : ℝ) ≤ (A.card:ℝ)*(2*J) + X^β * ∑ n ∈ A, R n J := by
  have hx' : 0 < X := by linarith
  rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n hn => ?_
  let k := N n - 2*J
  have hk : (k:ℝ) ≤ X^β * R n J := by
    calc
      _ = ∑ _i ∈ Finset.range k, (1:ℝ) := by simp
      _ ≤ ∑ i ∈ Finset.range k, X^β * (s n (2*J+i))^2 := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hh := Finset.mem_range.mp hi
        have h := (p.count n hn (2*J+i)).mp (by unfold k at hh; omega)
        exact h.le.trans (mul_le_mul_of_nonneg_right (p.threshold n hn) (sq_nonneg _))
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (p.cut n hn J k) (by positivity)
  have hnat : N n ≤ 2*J+k := by unfold k; omega
  exact (show (N n:ℝ) ≤ 2*J+(k:ℝ) by exact_mod_cast hnat).trans (by linarith)

theorem half_order (hx : 1 ≤ X) (hc : 1 ≤ C) (p : Spectrum A X C β s R T N) :
    ∑ n ∈ A, (N n:ℝ) ≤ (A.card:ℝ)*C*X^(β/4) := by
  have hx' : 0 < X := by linarith
  have hc' : 0 < C := by linarith
  rw [mul_assoc, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun n hn => ?_
  cases he : N n with
  | zero => simp; positivity
  | succ j =>
    have hs : 1 ≤ X^β * |s n j|^2 := by
      rw [sq_abs]
      exact ((p.count n hn j).mp (by omega)).le.trans
        (mul_le_mul_of_nonneg_right (p.threshold n hn) (sq_nonneg _))
    have hd := pow_le_pow_left₀ (by positivity) (p.decay n hn j) 2
    push_cast
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp
    rw [mul_pow, ← Real.rpow_mul_natCast hx'.le, show β/4*(↑(4:ℕ):ℝ) = β by push_cast; ring]
    have h := mul_le_mul_of_nonneg_right hs (pow_nonneg (show 0 ≤ (j:ℝ)+1 by positivity) 4)
    linarith only [h, mul_le_mul_of_nonneg_left hd (show 0 ≤ X^β by positivity)]

theorem no_cut (hx : 1 ≤ X) (p : Spectrum A X C β s R T N) (m : Moment A X C θ η R) :
    ∑ n ∈ A, (N n:ℝ) ≤ (A.card:ℝ)*C*X^(β-θ) := by
  have hx' : 0 < X := by linarith
  have h := rank_count hx p 0
  simp only [Nat.cast_zero, mul_zero, zero_add] at h
  refine h.trans ((mul_le_mul_of_nonneg_left m.full (by positivity : 0 ≤ X^β)).trans_eq ?_)
  rw [sub_eq_add_neg, Real.rpow_add hx']
  ring

theorem cut_at_scale (hx : 1 ≤ X) (hc : 1 ≤ C) (p : Spectrum A X C β s R T N)
    (m : Moment A X C θ η R) {j : ℝ} (hj : 0 ≤ j) (hmain : β-θ ≤ 3*j)
    (herr : β-η ≤ 2*j) :
    ∑ n ∈ A, (N n:ℝ) ≤ (A.card:ℝ)*(6*C)*X^j := by
  have hx' : 0 < X := by linarith
  have hc' : 0 < C := by linarith
  let J := ⌈X^j⌉₊
  have h1 := Real.one_le_rpow hx hj
  have h2 : X^j ≤ (J:ℝ) := Nat.le_ceil _
  have h3 : (J:ℝ) ≤ 2*X^j := by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ X^j)]
  have hj1 : (1:ℝ) ≤ J := h1.trans h2
  have hjn : 1 ≤ J := by exact_mod_cast hj1
  have ha : X^β * (X^(-θ)/(J:ℝ)^2) ≤ X^j := by
    rw [← mul_div_assoc, ← Real.rpow_add hx', div_le_iff₀ (by positivity)]
    calc
      _ ≤ X^(j+j*↑(2:ℕ)) := Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith)
      _ ≤ _ := by
        rw [Real.rpow_add hx', Real.rpow_mul_natCast hx'.le]
        gcongr
  have hb : X^β * (X^(-η)/(J:ℝ)) ≤ X^j := by
    rw [← mul_div_assoc, ← Real.rpow_add hx', div_le_iff₀ (by linarith : (0:ℝ) < J)]
    calc
      _ ≤ X^(j+j) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
      _ ≤ _ := by rw [Real.rpow_add hx']; gcongr
  have hcost : (2:ℝ)*J ≤ 4*C*X^j := by
    linarith [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ X^j)]
  refine (rank_count hx p J).trans ?_
  have hsum := mul_le_mul_of_nonneg_left (m.localHS J hjn) (by positivity : 0 ≤ X^β)
  have hadd := mul_le_mul_of_nonneg_left (add_le_add ha hb) (by positivity : 0 ≤ (A.card:ℝ)*C)
  linarith only [hsum,hadd,mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg (α := ℝ) A.card)]

def slope (θ β : ℝ) := if β ≤ θ then β-θ else (β-θ)/3

theorem piecewise (hx : 1 ≤ X) (hc : 1 ≤ C) (p : Spectrum A X C β s R T N)
    (m : Moment A X C θ η R) (gate : β ≤ 3*η-2*θ ∨ 4*θ ≤ β) :
    ∑ n ∈ A, (N n:ℝ) ≤ (A.card:ℝ)*(6*C)*X^(slope θ β) := by
  have hx' : 0 < X := by linarith
  have hc' : 0 < C := by linarith
  unfold slope
  split
  · refine (no_cut hx p m).trans ?_
    gcongr; linarith
  · rename_i h
    rcases gate with h₁|h₂
    · exact cut_at_scale hx hc p m (by linarith) (by linarith) (by linarith)
    · refine (half_order hx hc p).trans ?_
      apply mul_le_mul _ (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
        (by positivity) (by positivity)
      gcongr; linarith

theorem central (hx : 1 ≤ X) (hc : 1 ≤ C) (ht : θ ≤ 1) (hb : β ≤ 1)
    (size : (A.card:ℝ) ≤ X) (p : Spectrum A X C β s R T N) (m : Moment A X C θ 1 R) :
    ∑ n ∈ A, (N n:ℝ) ≤ 6*C * X^(1+slope θ β) := by
  have hx' : 0 < X := by linarith
  have hc' : 0 < C := by linarith
  refine (piecewise hx hc p m (Or.inl (by linarith))).trans ?_
  rw [Real.rpow_add hx', Real.rpow_one, ← mul_assoc (6*C) X, mul_comm (6*C) X]
  gcongr

theorem central_all (hx : 1 ≤ X) (hc : 1 ≤ C) (ht : θ ≤ 1) (size : (A.card:ℝ) ≤ X)
    (p : Spectrum A X C 1 s R T N) (m : Moment A X C θ 1 R) :
    ∑ n ∈ A, (N n:ℝ) ≤ 6*C * X^(1+(1-θ)/3) := by
  have he : slope θ 1 = (1-θ)/3 := by unfold slope; split <;> linarith
  rw [← he]
  exact central hx hc ht le_rfl size p m

theorem nine_eighths (hx : 1 ≤ X) (hc : 1 ≤ C) (size : (A.card:ℝ) ≤ X)
    (p : Spectrum A X C 1 s R T N) (m : Moment A X C (5/8) 1 R) :
    ∑ n ∈ A, (N n:ℝ) ≤ 6*C * X^((9:ℝ)/8) := by
  convert central_all hx hc (by norm_num) size p m using 2
  norm_num

theorem seventeen_fifteenths (hx : 1 ≤ X) (hc : 1 ≤ C) (size : (A.card:ℝ) ≤ X)
    (p : Spectrum A X C 1 s R T N) (m : Moment A X C (3/5) 1 R) :
    ∑ n ∈ A, (N n:ℝ) ≤ 6*C * X^((17:ℝ)/15) := by
  convert central_all hx hc (by norm_num) size p m using 2
  norm_num

def twinGain (θ η : ℝ) := max (η/2) (η-(1-θ))

theorem twin {h : ℝ} (hx : 1 ≤ X) (hc : 1 ≤ C) (hb : β ≤ 1) (ht : θ ≤ 3/4)
    (p : Spectrum A X C β s R T N)
    (short : Moment A X C (h/2) h R) (long : Moment A X C (h-(1-θ)) h R) :
    ∑ n ∈ A, (N n:ℝ) ≤ (A.card:ℝ)*(6*C)*X^(slope (twinGain θ h) β) := by
  unfold twinGain
  rcases le_total (h/2) (h-(1-θ)) with hl|hs
  · rw [max_eq_right hl]
    exact piecewise hx hc p long (Or.inl (by linarith))
  · rw [max_eq_left hs]
    apply piecewise hx hc p short
    rcases le_total β (2*h) with h'|h'
    · left; linarith
    · right; linarith

theorem twin_crossover (h : ℝ) :
    twinGain (3/5) h < twinGain (5/8) h ↔ 3/4 < h := by
  unfold twinGain
  simp only [max_def]
  split_ifs <;> constructor <;> intro <;> linarith

theorem gain_of_moment (u v : ℝ) :
    3 - (5-u-2*v)/2 = 1/2 + (u+2*v)/2 ∧
    (1/4 ≤ u+2*v → 5/8 ≤ 3 - (5-u-2*v)/2) ∧
    (1/5 ≤ u+2*v → 3/5 ≤ 3 - (5-u-2*v)/2) := by
  refine ⟨by ring, fun _ => ?_, fun _ => ?_⟩ <;> linarith

/-- E h is the sum over targets of integrated squared increments, with
the normalization of the pulled-back measures already included. -/
structure Moving (A : Finset ℕ) (X C θ η : ℝ) (E : ℝ → ℝ) : Prop where
  integrable : ∀ t ∈ Set.Icc (0:ℝ) 1, IntervalIntegrable E MeasureTheory.volume 0 t
  energy : ∀ h ∈ Set.Icc (0:ℝ) 1, E h ≤
    h * ((A.card:ℝ)*C*X^(-θ)) + (A.card:ℝ)*C*X^(-η)

structure Compression (A : Finset ℕ) (R : ℕ → ℕ → ℝ) (E : ℝ → ℝ) : Prop where
  initial : ∑ n ∈ A, R n 0 ≤ ∑ n ∈ A, R n 1
  diagonal : ∀ J : ℕ, 1 ≤ J → ∑ n ∈ A, R n J ≤ ∫ h in (0:ℝ)..1/(J:ℝ), E h

theorem integrate_window {E : ℝ → ℝ} (hx : 1 ≤ X) (hc : 1 ≤ C) (ht : θ ≤ η)
    (w : Moving A X C θ η E) (d : Compression A R E) : Moment A X (2*C) θ η R := by
  have hx' : 0 < X := by linarith
  have hc' : 0 < C := by linarith
  have hJ (J : ℕ) (hj : 1 ≤ J) :
      ∑ n ∈ A, R n J ≤ (A.card:ℝ)*C*(X^(-θ)/(J:ℝ)^2 + X^(-η)/J) := by
    have hj' : (1:ℝ) ≤ J := by exact_mod_cast hj
    have ht0 : 0 ≤ 1/(J:ℝ) := by positivity
    have ht1 : 1/(J:ℝ) ≤ 1 := one_div_le_one_div_of_le (by norm_num) hj' |>.trans (by norm_num)
    let L := (A.card:ℝ)*C*X^(-θ)
    let B := (A.card:ℝ)*C*X^(-η)
    have hi : IntervalIntegrable (fun h : ℝ => h*L) MeasureTheory.volume 0 (1/J) :=
      (by fun_prop : Continuous (fun h : ℝ => h*L)).intervalIntegrable _ _
    refine (d.diagonal J hj).trans ((intervalIntegral.integral_mono_on ht0
      (w.integrable _ ⟨ht0,ht1⟩) (hi.add (intervalIntegrable_const (c := B)))
      (fun h hh => w.energy h ⟨hh.1,hh.2.trans ht1⟩)).trans ?_)
    rw [intervalIntegral.integral_add hi intervalIntegrable_const,
      intervalIntegral.integral_mul_const, integral_id, intervalIntegral.integral_const,
      smul_eq_mul]
    dsimp only [L,B]
    have hpos : 0 ≤ (A.card:ℝ)*C*X^(-θ)/(J:ℝ)^2 := by positivity
    linear_combination hpos / 2
  constructor
  · have h := d.initial.trans (hJ 1 le_rfl)
    simp only [Nat.cast_one, one_pow, div_one] at h
    have he := Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg ht)
    linarith only [h, mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (A.card:ℝ)*C)]
  · intro J hj
    refine (hJ J hj).trans ?_
    gcongr; linarith

theorem window_to_nine_eighths {E : ℝ → ℝ} (hx : 1 ≤ X) (hc : 1 ≤ C)
    (size : (A.card:ℝ) ≤ X) (p : Spectrum A X (2*C) 1 s R T N)
    (w : Moving A X C (5/8) 1 E) (d : Compression A R E) :
    ∑ n ∈ A, (N n:ℝ) ≤ 6*(2*C) * X^((9:ℝ)/8) :=
  nine_eighths hx (by linarith) size p (integrate_window hx hc (by norm_num) w d)

#print axioms strict_root
#print axioms right_unique
#print axioms rank_count
#print axioms half_order
#print axioms no_cut
#print axioms cut_at_scale
#print axioms piecewise
#print axioms central
#print axioms central_all
#print axioms nine_eighths
#print axioms seventeen_fifteenths
#print axioms twin
#print axioms twin_crossover
#print axioms gain_of_moment
#print axioms integrate_window
#print axioms window_to_nine_eighths

end
end CentralZeroDensity
