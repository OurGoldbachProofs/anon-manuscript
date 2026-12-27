module
public import Mathlib.Algebra.Order.Ring.Pow
public import LorentzianMatroidExpansion.CapGurvits

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace LorentzianMatroidExpansion.Capacity

open Finset


/-- A weighted arithmetic-geometric mean inequality in integral powers. -/
theorem split_power (n : ℕ) (x t : ℝ) (hx : 0 < x) (ht : 0 < t) :
    t * (x / (n : ℝ)) ^ n ≤ ((x+t) / ((n : ℝ)+1))^(n+1) := by
  by_cases h : n = 0
  · subst n
    simp [hx.le]
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
  let r := x / n
  let a := (x+t)/((n : ℝ)+1)
  have hr : 0 < r := div_pos hx hn
  have ha : 0 < a := div_pos (add_pos hx ht) (by positivity)
  have h₁ := one_add_mul_le_pow
    (show -2 ≤ a/r-1 by linarith only [div_pos ha hr]) (n+1)
  rw [add_sub_cancel, div_pow, le_div_iff₀ (pow_pos hr _), Nat.cast_add, Nat.cast_one,
    pow_succ r] at h₁
  have he : (1 + ((n : ℝ)+1)*(a/r - 1))*r = t := by
    rw [add_mul, one_mul, mul_assoc, sub_mul, div_mul_cancel₀ _ hr.ne', one_mul]
    unfold a r
    field_simp
    ring
  rw [mul_comm (r ^ n), ← mul_assoc, he] at h₁
  exact h₁

theorem power_pos (x : ℝ) (hx : 0 < x) (n : ℕ) : 0 < (x / (n : ℝ)) ^ n := by
  by_cases h : n = 0
  · simp [h]
  exact pow_pos (div_pos hx (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))) _

theorem scale_pos (n : ℕ) : 0 < (n : ℝ)^n := by
  by_cases h : n = 0
  · simp [h]
  exact pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)) _

variable {I : Type} [Fintype I] [DecidableEq I] {p : Table I} {x : Vec I}

/-- A monomial divided by the product of the powers of its exponents. -/
def normalized (m : Multiset I) (x : Vec I) : ℝ :=
  ∏ i, (x i / (m.count i : ℝ)) ^ m.count i

theorem normalized_pos (m : Multiset I) (hx : ∀ i, 0 < x i) :
    0 < normalized m x := prod_pos fun i _ => power_pos _ (hx i) _

theorem normalized_step (m : Multiset I) (i : I) (hx : ∀ j, 0 < x j) {t : ℝ}
    (ht : 0 < t) : t * normalized m x ≤ normalized (i ::ₘ m) (raised x i t) := by
  unfold normalized
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i), ← mul_assoc]
  have eq : (∏ j ∈ univ.erase i,
      (raised x i t j / (((i ::ₘ m).count j : ℕ) : ℝ)) ^ (i ::ₘ m).count j) =
      ∏ j ∈ univ.erase i, (x j / (m.count j : ℝ)) ^ m.count j := by
    apply prod_congr rfl
    intro j hj
    have hji := (mem_erase.mp hj).1
    simp [Multiset.count_cons_of_ne hji, raised, point, hji]
  rw [eq]
  apply mul_le_mul_of_nonneg_right
  · simp only [raised, Pi.add_apply, Pi.smul_apply, smul_eq_mul, point, ↓reduceIte,
      mul_one, Multiset.count_cons_self, Nat.cast_add, Nat.cast_one]
    exact split_power _ _ _ (hx i) ht
  · exact (prod_pos fun j _ => power_pos _ (hx j) _).le

def MultiLower (m : Multiset I) (p : Table I) (c : ℝ) : Prop :=
  ∀ x : Vec I, (∀ i, 0 < x i) →
    c * (m.card : ℝ)^m.card * normalized m x ≤ diag p m.card x

theorem multi_step {m : Multiset I} {i : I} (hp : NN p) (hg : Good (m.card+1) p)
    {c : ℝ} (hc : 0 < c) (h : MultiLower (i ::ₘ m) p c) : MultiLower m (slot p i) c := by
  unfold MultiLower at h
  rw [Multiset.card_cons, Nat.cast_add, Nat.cast_one] at h
  intro x hx
  have hsize : 0 < ((m.card : ℝ)+1)^(m.card+1) := by positivity
  have he : 0 < diag p (m.card+1) x :=
    lt_of_lt_of_le (mul_pos (mul_pos hc hsize) (normalized_pos _ hx)) (h x hx)
  have hslot : NN (slot p i) := fun _ => hp _
  have hd := diag_nonneg hslot m.card (fun j => (hx j).le)
  have hm := mul_pos (mul_pos hc hsize) (normalized_pos m hx)
  have hopt := optimize m.card _ _ _ he hd hm (by
    intro t ht
    have ht' := raised_pos hx i ht
    have htan := tangent m.card hp hg hx ht' he
    rw [raised_tangent] at htan
    apply le_trans _ htan
    apply mul_le_mul_of_nonneg_right _ (pow_pos he _).le
    apply le_trans _ (h _ ht')
    rw [mul_assoc _ (normalized m x), mul_comm (normalized m x)]
    exact mul_le_mul_of_nonneg_left (normalized_step m i hx ht) (mul_pos hc hsize).le)
  apply le_of_mul_le_mul_left _ hsize
  linarith only [hopt]

theorem multi_coefficient (m : Multiset I) (hp : NN p) (hg : Good m.card p)
    {c : ℝ} (hc : 0 ≤ c) (h : MultiLower m p c) : c ≤ p m := by
  rcases hc.eq_or_lt with hc | hc
  · rw [← hc]
    exact hp _
  induction m using Multiset.induction_on generalizing p with
  | empty =>
    simpa [normalized, diag, mix_nil] using h (fun _ => 1) (fun _ => one_pos)
  | cons i m ih =>
    rw [Multiset.card_cons] at hg
    have hslot : Good m.card (slot p i) := by
      rw [← deriv_point]
      exact hg.deriv (by intro j; unfold point; split <;> norm_num)
    exact ih (p := slot p i) (fun _ => hp _) hslot (multi_step hp hg hc h)

/-- The factorial-normalized ordinary coefficient with an arbitrary exponent. -/
def coeff (p : Table I) (m : Multiset I) : ℝ :=
  p m / ∏ i, (Nat.factorial (m.count i) : ℝ)

theorem multidegree (m : Multiset I) (hp : NN p) (hg : Good m.card p)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ x : Vec I, (∀ i, 0 < x i) →
      C * (∏ i, x i ^ m.count i) ≤ eval p m.card x) :
    C * (Nat.factorial m.card : ℝ) / (m.card : ℝ)^m.card *
      (∏ i, (m.count i : ℝ)^m.count i / (Nat.factorial (m.count i) : ℝ)) ≤ coeff p m := by
  have ha := scale_pos m.card
  have hb : 0 < (Nat.factorial m.card : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hw : 0 < ∏ i, (m.count i : ℝ)^m.count i := prod_pos fun _ _ => scale_pos _
  rw [prod_div_distrib, ← mul_div_assoc, coeff]
  apply div_le_div_of_nonneg_right _ (prod_nonneg fun _ _ => Nat.cast_nonneg _)
  apply multi_coefficient m hp hg (mul_nonneg (div_nonneg (mul_nonneg hc hb.le) ha.le) hw.le)
  intro x hx
  have h₁ := (le_div_iff₀ hb).mp (h x hx)
  simp only [normalized, div_pow, prod_div_distrib]
  apply le_trans _ h₁
  field_simp
  exact le_rfl

end LorentzianMatroidExpansion.Capacity
