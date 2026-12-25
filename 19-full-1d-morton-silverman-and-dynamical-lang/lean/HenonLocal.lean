import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Henon

open Finset

variable {K : Type*} [Field K] {d : ℕ} {R A : ℝ} {x y a : K}

def lowerTerms (d : ℕ) (c : ℕ → K) (x : K) : K := ∑ i ∈ range (d - 1), c i * x ^ i

def centered (d : ℕ) (c : ℕ → K) (x : K) : K := x ^ d + lowerTerms d c x

theorem radius_controls (hR : 1 ≤ R) (hA : 1 ≤ A) :
    R ≤ A ^ 2 * R ∧ A ≤ A ^ 2 * R := by
  have hR₀ : 0 ≤ R := by linarith only [hR]
  have hA₀ : 0 ≤ A := by linarith only [hA]
  exact ⟨le_mul_of_one_le_left hR₀ (one_le_pow₀ hA),
    (le_mul_of_one_le_left hA₀ hA).trans
      (by rw [← sq]; exact le_mul_of_one_le_right (sq_nonneg A) hR)⟩

theorem leading_product {X : ℝ} (hd : 2 ≤ d) :
    X * X ^ (d - 1) = X ^ d := by
  rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]

variable (av : AbsoluteValue K ℝ) {c : ℕ → K}

/-- One factor R is retained and all other factors bounded by |x|. -/
theorem term_bound (hR : 1 ≤ R) (hx : R ≤ av x)
    (hc : ∀ i < d - 1, av (c i) ≤ R ^ (d - i))
    {i : ℕ} (hi : i < d - 1) :
    av (c i * x ^ i) ≤ R * av x ^ (d - 1) := by
  have hr : 0 ≤ R := by linarith only [hR]
  rw [av.map_mul, av.map_pow]
  refine (mul_le_mul_of_nonneg_right (hc i hi) (pow_nonneg (av.nonneg _) _)).trans ?_
  rw [show d - i = (d - 1 - i) + 1 by omega, pow_succ', mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hr
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hx _) (pow_nonneg (av.nonneg _) _)).trans_eq
    (by rw [← pow_add, Nat.sub_add_cancel hi.le])

theorem sum_bound (s : Finset ℕ) (u : ℕ → K) {B : ℝ} (hu : ∀ i ∈ s, av (u i) ≤ B) :
    av (∑ i ∈ s, u i) ≤ (s.card : ℝ) * B := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_comm ((s.card : ℝ) * B)]
    exact (av.add_le _ _).trans (add_le_add (hu i (mem_insert_self _ _))
      (ih (fun j hj => hu j (mem_insert_of_mem hj))))

theorem finite_dominance (hna : IsNonarchimedean av) (hd : 2 ≤ d)
    (hR : 1 ≤ R) (hx : R < av x) (ha : A < av x)
    (hc : ∀ i < d - 1, av (c i) ≤ R ^ (d - i))
    {w : K} (hw : av w ≤ A * av x) :
    av (centered d c x - w) = av x ^ d := by
  have hx₁ := hR.trans hx.le
  have hx₀ : 0 < av x := by linarith only [hx₁]
  have hs : av (lowerTerms d c x) < av x ^ d := by
    have hne : (range (d - 1)).Nonempty := ⟨0, mem_range.mpr (by omega)⟩
    obtain ⟨i, hi, he⟩ := hna.finset_image_add_of_nonempty (fun j => c j * x ^ j) hne
    refine (he.trans (term_bound av hR hx.le hc (mem_range.mp hi))).trans_lt ?_
    exact (mul_lt_mul_of_pos_right hx (pow_pos hx₀ _)).trans_eq (leading_product hd)
  have hw' : av w < av x ^ d := calc
    av w ≤ A * av x := hw
    _ < av x * av x := mul_lt_mul_of_pos_right ha hx₀
    _ ≤ av x ^ d := by rw [← sq]; exact pow_le_pow_right₀ hx₁ hd
  have hl : av (lowerTerms d c x + -w) < av (x ^ d) := by
    rw [av.map_pow]
    apply (hna _ _).trans_lt
    rw [av.map_neg]
    exact max_lt hs hw'
  rw [centered, sub_eq_add_neg, add_assoc, hna.add_eq_left_of_lt av.map_neg hl, av.map_pow]

theorem arch_threshold (hR : 1 ≤ R) (hA : 1 ≤ A) {X : ℝ}
    (hx : 16 * ((d : ℝ) + 1) * A ^ 2 * R < X) :
    16 * ((d : ℝ) + 1) * R < X ∧ 16 * A < X := by
  rw [mul_assoc] at hx
  obtain ⟨hr, ha⟩ := radius_controls hR hA
  have hpos : 0 ≤ 16 * ((d : ℝ) + 1) := by positivity
  refine ⟨(mul_le_mul_of_nonneg_left hr hpos).trans_lt hx, ?_⟩
  have h1 : 16 ≤ 16 * ((d : ℝ) + 1) := by linarith only [Nat.cast_nonneg (α := ℝ) d]
  exact (mul_le_mul h1 ha (by linarith only [hA]) hpos).trans_lt hx

theorem arch_tail_bound (hd : 2 ≤ d) (hR : 1 ≤ R)
    (hx : 16 * ((d : ℝ) + 1) * R < av x)
    (hc : ∀ i < d - 1, av (c i) ≤ R ^ (d - i)) :
    16 * av (lowerTerms d c x) ≤ av x ^ d := by
  have hr : 0 ≤ R := by linarith only [hR]
  have hxR : R ≤ av x := by
    linarith only [hR, hx, mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hr]
  have ht := sum_bound av (range (d - 1)) (fun i => c i * x ^ i)
    (fun _ hi => term_bound av hR hxR hc (mem_range.mp hi))
  rw [card_range] at ht
  have hn : (↑(d - 1) : ℝ) ≤ (d : ℝ) + 1 := by
    exact_mod_cast (show d - 1 ≤ d + 1 by omega)
  calc
    16 * av (lowerTerms d c x) ≤ 16 * (↑(d - 1) * (R * av x ^ (d - 1))) :=
      mul_le_mul_of_nonneg_left ht (by norm_num)
    _ = 16 * (↑(d - 1) : ℝ) * R * av x ^ (d - 1) := by ring
    _ ≤ av x * av x ^ (d - 1) :=
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hn (by norm_num)) hr).trans hx.le)
          (pow_nonneg (av.nonneg x) _)
    _ = av x ^ d := leading_product hd

theorem arch_dominance (hd : 2 ≤ d) (hR : 1 ≤ R) (hA : 1 ≤ A)
    (hx : 16 * ((d : ℝ) + 1) * A ^ 2 * R < av x)
    (hc : ∀ i < d - 1, av (c i) ≤ R ^ (d - i))
    {w : K} (hw : av w ≤ A * av x) :
    av x ^ d ≤ 4 * av (centered d c x - w) ∧ av (centered d c x - w) ≤ 4 * av x ^ d := by
  obtain ⟨hr, ha⟩ := arch_threshold hR hA hx
  have hs := arch_tail_bound av hd hR hr hc
  have hx₁ : 1 ≤ av x := by linarith only [hA, ha]
  have hw' : 16 * av w ≤ av x ^ d := calc
    16 * av w ≤ 16 * (A * av x) := mul_le_mul_of_nonneg_left hw (by norm_num)
    _ ≤ av x ^ 2 := by
      rw [← mul_assoc, sq]
      exact mul_le_mul_of_nonneg_right ha.le (av.nonneg x)
    _ ≤ av x ^ d := pow_le_pow_right₀ hx₁ hd
  have hl := av.le_add (x ^ d) (lowerTerms d c x)
  have hu := av.add_le (x ^ d) (lowerTerms d c x)
  rw [av.map_pow] at hl hu
  have hp := pow_nonneg (av.nonneg x) d
  unfold centered
  constructor
  · linarith only [hl, hs, hw', hp, av.le_sub (x ^ d + lowerTerms d c x) w]
  · linarith only [hu, hs, hw', hp, av.sub_le_add (x ^ d + lowerTerms d c x) w]

/-- Transfer a leading term estimate through either scalar 1 or a⁻¹.
The hypothesis on the inverse is needed for the lower bound. -/
theorem scaled_escape {B : ℝ} {r t : K} (hd : 2 ≤ d) (hB : 1 ≤ B) (hA : 1 ≤ A)
    (hx : B * A < av x) (ht : t ≠ 0) (h₁ : av t ≤ A) (h₂ : av t⁻¹ ≤ A)
    (hl : av x ^ d ≤ B * av r) (hu : av r ≤ B * av x ^ d) :
    av x < av (t * r) ∧ av x ^ d / (B * A) ≤ av (t * r) ∧
      av (t * r) ≤ B * A * av x ^ d := by
  have hb := one_le_mul_of_one_le_of_one_le hB hA
  have hx₁ := hb.trans hx.le
  have h₀ : 0 < B * A := by linarith only [hb]
  have he : av x ^ d / (B * A) ≤ av (t * r) := by
    apply (div_le_iff₀ h₀).mpr
    have hi : av r ≤ A * av (t * r) := calc
      av r = av t⁻¹ * av (t * r) := by rw [← av.map_mul, inv_mul_cancel_left₀ ht]
      _ ≤ A * av (t * r) := mul_le_mul_of_nonneg_right h₂ (av.nonneg _)
    exact hl.trans ((mul_le_mul_of_nonneg_left hi (by linarith only [hB])).trans_eq (by ring))
  refine ⟨lt_of_lt_of_le ?_ he, he, ?_⟩
  · apply (lt_div_iff₀ h₀).mpr
    have hx₀ : 0 < av x := by linarith only [hx₁]
    exact (mul_lt_mul_of_pos_left hx hx₀).trans_le (by
      rw [← sq]
      exact pow_le_pow_right₀ hx₁ hd)
  rw [av.map_mul]
  exact (mul_le_mul h₁ hu (av.nonneg _) (by linarith only [hA])).trans_eq (by ring)

theorem both_directions {B : ℝ} (hd : 2 ≤ d) (hB : 1 ≤ B) (hA : 1 ≤ A)
    (hx : B * A < av x) (ha : a ≠ 0) (ha₁ : av a ≤ A) (ha₂ : av a⁻¹ ≤ A)
    (hy : av y ≤ av x) (he : ∀ w : K, av w ≤ A * av x →
      av x ^ d ≤ B * av (centered d c x - w) ∧ av (centered d c x - w) ≤ B * av x ^ d) :
    let p := centered d c x
    let u := p - a * y
    let v := a⁻¹ * (p - y)
    (av x < av u ∧ av x ^ d / (B * A) ≤ av u ∧ av u ≤ B * A * av x ^ d) ∧
    (av x < av v ∧ av x ^ d / (B * A) ≤ av v ∧ av v ≤ B * A * av x ^ d) := by
  have hw : av (a * y) ≤ A * av x := by
    rw [av.map_mul]
    exact mul_le_mul ha₁ hy (av.nonneg _) (by linarith only [hA])
  obtain ⟨hf, hf'⟩ := he _ hw
  obtain ⟨hb, hb'⟩ := he y (hy.trans (le_mul_of_one_le_left (av.nonneg x) hA))
  constructor
  · simpa only [one_mul] using scaled_escape av hd hB hA hx one_ne_zero
      (by rw [av.map_one]; exact hA) (by rw [inv_one, av.map_one]; exact hA) hf hf'
  · exact scaled_escape av hd hB hA hx (inv_ne_zero ha) ha₂ (by rw [inv_inv]; exact ha₁) hb hb'

theorem escape_finite (hna : IsNonarchimedean av) (hd : 2 ≤ d)
    (hR : 1 ≤ R) (hA : 1 ≤ A) (ha : a ≠ 0) (ha₁ : av a ≤ A) (ha₂ : av a⁻¹ ≤ A)
    (hc : ∀ i < d - 1, av (c i) ≤ R ^ (d - i))
    (hx : A ^ 2 * R < av x) (hy : av y ≤ av x) :
    let p := centered d c x
    let u := p - a * y
    let v := a⁻¹ * (p - y)
    (av x < av u ∧ av x ^ d / A ≤ av u ∧ av u ≤ A * av x ^ d) ∧
    (av x < av v ∧ av x ^ d / A ≤ av v ∧ av v ≤ A * av x ^ d) := by
  obtain ⟨h₁, h₂⟩ := radius_controls hR hA
  have he (w : K) (hw : av w ≤ A * av x) :
      av x ^ d ≤ 1 * av (centered d c x - w) ∧ av (centered d c x - w) ≤ 1 * av x ^ d := by
    rw [finite_dominance av hna hd hR (h₁.trans_lt hx) (h₂.trans_lt hx) hc hw]
    simp
  simpa only [one_mul] using both_directions av hd le_rfl hA
    (by rw [one_mul]; exact h₂.trans_lt hx) ha ha₁ ha₂ hy he

theorem escape_arch (hd : 2 ≤ d)
    (hR : 1 ≤ R) (hA : 1 ≤ A) (ha : a ≠ 0) (ha₁ : av a ≤ A) (ha₂ : av a⁻¹ ≤ A)
    (hc : ∀ i < d - 1, av (c i) ≤ R ^ (d - i))
    (hx : 16 * ((d : ℝ) + 1) * A ^ 2 * R < av x) (hy : av y ≤ av x) :
    let p := centered d c x
    let u := p - a * y
    let v := a⁻¹ * (p - y)
    (av x < av u ∧ av x ^ d / (4 * A) ≤ av u ∧ av u ≤ 4 * A * av x ^ d) ∧
    (av x < av v ∧ av x ^ d / (4 * A) ≤ av v ∧ av v ≤ 4 * A * av x ^ d) := by
  have hh := (arch_threshold hR hA hx).2
  exact both_directions av hd (by norm_num : (1 : ℝ) ≤ 4) hA
    (by linarith only [hA, hh]) ha ha₁ ha₂ hy (fun _ hw => arch_dominance av hd hR hA hx hc hw)

#print axioms radius_controls
#print axioms leading_product
#print axioms term_bound
#print axioms sum_bound
#print axioms finite_dominance
#print axioms arch_threshold
#print axioms arch_tail_bound
#print axioms arch_dominance
#print axioms scaled_escape
#print axioms both_directions
#print axioms escape_finite
#print axioms escape_arch
end Henon
